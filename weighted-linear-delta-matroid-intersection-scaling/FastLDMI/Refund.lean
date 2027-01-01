import FastLDMI.Audit.Refund.Public

/-! # Dynamic registry settlement and expired reserve

See Refund.md. The namespace is
`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund`.

* `clips_iff`, `zero_on_reset`, `settles_step` characterize both subtractions.
* `history_eq`, `fresh_eq`, `unspent_iff` handle any command stream.
* `Observe.burst`, `Observe.resumed`, `Observe.replay` recover the actual
  commands and split the charges for a running device.
* Instantiate `Startup.probe` and `Startup.playback` with `sensorStart` or
  `deskStart` to include the initialization of the respective tables.
-/
