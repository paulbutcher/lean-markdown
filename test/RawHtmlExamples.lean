-- Copyright (c) 2026 Paul Butcher. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import CommonMark
meta import CommonMark

@[expose] public section

-- Processing instructions at the edge of the CommonMark 0.31.2 definition, which the vendored
-- spec suite does not reach. Expected outputs are md4c's.

private def render (s : String) : String := CommonMark.renderHtml (CommonMark.parseDocument s)

#guard render "a <?> b" == "<p>a &lt;?&gt; b</p>\n"
#guard render "a <?> b ?> c" == "<p>a <?> b ?> c</p>\n"
#guard render "a <??> b" == "<p>a <??> b</p>\n"
#guard render "a <?x?> b" == "<p>a <?x?> b</p>\n"
