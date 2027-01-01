import FastLDMI.Audit.Reader.Certified

/-!
# The control charges of the direct physical reader

In `FastLDMI.Blocking.Tree.BandInput.Swift.Wrapper` the visit is a
derivation of the actual search on the installed kit. The command list
has just four nested calls. Their times come from those calls. Every
other command costs one. Address interpretation is confined to the
comparison with the mathematical reader.

* `direct` identifies the calls on every valid invocation. `prepared`
  counts the projection of the diagonal record in a prepared input.
* Before the chart, 26 operations compute the shape and room fields,
  12 forward the six face references, and 20 pass arguments and results
  to and from setup and search. Together with the extra projection
  these take 59 of the 60 units allowed in `cpuTime`.
* The remaining routing, argument, and result operations take 61 for
  the circuit, 15 for the decoder and 7 for the solution. These 83
  operations fit in the 200 units allowed in `physicalValue`.
* `FastLDMI.Blocking.Tree.Tier.Wide.dispatch_certified` includes the
  same numeric service, at the cost of the actual callback sequence
  once. It proves the full period guarantees for the smaller charge.

The two allowances are upper bounds. The refinement gives the same
returned values, with a strictly smaller control cost.
-/
