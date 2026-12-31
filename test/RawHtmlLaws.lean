-- Copyright (c) 2026 Paul Butcher. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import CommonMark

@[expose] public section

namespace CommonMark.Parser

/-- Searching for `?>` finds its first occurrence and nothing else, which is what a raw-HTML
    processing instruction needs of its closer: CommonMark ends one at the first `?>` after the
    opener, and a later or overlapping match would put the wrong text in the output.

    The left side holds when the search succeeds, splitting `cs` into `content` before the match
    and `after` beyond it. The right side says `cs` is exactly `content`, then `?>`, then
    `after`, and that `content` itself contains no `?>`, so no earlier occurrence was skipped.
    Together they say the search succeeds precisely at the first occurrence. -/
private theorem findNeedle_pi (cs content after : List Char) :
    findNeedle ['?', '>'] cs = some (content, after) ↔
      cs = content ++ ['?', '>'] ++ after ∧ ¬ ['?', '>'] <:+: content := by
  unfold findNeedle
  induction cs generalizing content after with
  | nil => simp [findNeedleF, isPrefixOfChars]
  | cons c rest ih =>
    simp only [List.length_cons]
    rw [findNeedleF]
    by_cases hA : c = '?' ∧ ∃ t, rest = '>' :: t
    · obtain ⟨rfl, t, rfl⟩ := hA
      simp only [isPrefixOfChars, beq_self_eq_true, Bool.and_true, ite_true, List.length_cons,
        List.length_nil, List.drop_succ_cons, List.drop_zero, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        simp
      · rintro ⟨h, hn⟩
        match content, h with
        | [], h => simpa using h
        | [_], h => simp at h
        | _ :: _ :: _, h =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          exact absurd (List.infix_append [] ['?', '>'] _) hn
    · have hp : isPrefixOfChars ['?', '>'] (c :: rest) = false := by
        match rest with
        | [] => simp [isPrefixOfChars]
        | d :: t =>
          simp only [isPrefixOfChars, Bool.and_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases hc : c = '?'
          · subst hc
            exact Or.inr fun hd => hA ⟨rfl, t, by rw [hd]⟩
          · exact Or.inl (Ne.symm hc)
      simp only [hp, Bool.false_eq_true, ite_false]
      have hpre : ∀ b a, rest = b ++ ['?', '>'] ++ a → ¬ ['?', '>'] <+: c :: b := by
        rintro b a rfl hq
        rw [List.cons_prefix_cons] at hq
        obtain ⟨rfl, hq⟩ := hq
        match b, hq with
        | [], hq => simp at hq
        | d :: b, hq =>
          rw [List.cons_prefix_cons] at hq
          exact hA ⟨rfl, b ++ ['?', '>'] ++ a, by rw [hq.1]; rfl⟩
      cases hf : findNeedleF ['?', '>'] (rest.length + 1) rest with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨h, hn⟩
        match content, h with
        | [], h =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact hA ⟨h.1, after, h.2⟩
        | x :: b, h =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          have := (ih b after).mpr ⟨by simpa using h, fun hi => hn (List.infix_cons hi)⟩
          simp [hf] at this
      | some p =>
        obtain ⟨b, a⟩ := p
        have hb := (ih b a).mp hf
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          refine ⟨by simp [hb.1], ?_⟩
          rw [List.infix_cons_iff]
          rintro (hp | hi)
          · exact hpre b a hb.1 hp
          · exact hb.2 hi
        · rintro ⟨h, hn⟩
          match content, h with
          | [], h =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            exact absurd (hA ⟨h.1, after, h.2⟩) id
          | x :: b', h =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, h⟩ := h
            have := (ih b' after).mpr ⟨by simpa using h, fun hi => hn (List.infix_cons hi)⟩
            rw [hf] at this
            simp only [Option.some.injEq, Prod.mk.injEq] at this
            exact ⟨by rw [this.1], this.2⟩

/-- Inline raw HTML starting `<?` is matched as a processing instruction exactly as CommonMark
    0.31.2 section 6.6 defines one: `<?`, then text not containing `?>`, then `?>`. In
    particular the opener's `?` never doubles as the closer's, so `<?>` is not one.

    `matchInlineHtml` is given the input after the `<`, here `?` followed by `body`; the left
    side holds when it accepts that input, producing raw text `s` and leaving `after`
    unconsumed. The right side says `body` is some `content`, then `?>`, then `after`, with no
    `?>` inside `content`, and that `s` is the consumed input verbatim, `<?` through `?>`.
    Because `content` comes from `body`, which starts after the opener's `?`, the closer
    cannot reuse it. -/
theorem matchInlineHtml_pi (body after : List Char) (s : String) :
    matchInlineHtml ('?' :: body) = some (s, after) ↔
      ∃ content, body = content ++ ['?', '>'] ++ after ∧ ¬ ['?', '>'] <:+: content ∧
        s.toList = '<' :: '?' :: content ++ ['?', '>'] := by
  have hn : "?>".toList = ['?', '>'] := rfl
  simp only [matchInlineHtml, hn]
  cases hf : findNeedle ['?', '>'] body with
  | none =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro content h hc _
    simp [(findNeedle_pi body content after).mpr ⟨h, hc⟩] at hf
  | some p =>
    obtain ⟨content, a⟩ := p
    obtain ⟨hb, hc⟩ := (findNeedle_pi body content a).mp hf
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨content, hb, hc, by simp⟩
    · rintro ⟨content', h, hc', hs⟩
      rw [(findNeedle_pi body content' after).mpr ⟨h, hc'⟩] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      refine ⟨String.toList_injective ?_, rfl⟩
      simp [hs]

end CommonMark.Parser
