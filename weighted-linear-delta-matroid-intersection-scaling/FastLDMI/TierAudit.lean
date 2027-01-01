import FastLDMI.Blocking.Pipe.Tier.LiteLocalFront

/-! Additional execution refinements of the physical compressed band reader.

`FastLDMI.Blocking.Tree.BandInput.Swift.physicalReader_local` gives a concrete
scalar front with a zero matrix in its setup and all dormant row slots. The
supplied diagonal can be arbitrary outside ordinary same-band entries. The
actual numeric callback schedule has exactly the cost and outputs of the
rounds billed by the enclosing execution.
-/
