import FastLDMI.Audit.DigitSteps.Transfer

/-! # Operational execution of the weight-scaling layer

* `Scaling.DigitSteps.eval_spec` and `script_iff` prove the exact cost
  and value correspondence for every local expression and script.
* `Scaling.DigitSteps.scan_visits` checks all indices even on false inputs.
* `Scaling.DigitSteps.schedule` and `exact_half` constrain the actual log.
* `Scaling.DigitSteps.optimizer_spec` gives the unique log, optimum and
  bound of the completed integer scaling pass from its digit contract.
* `Global.Program.weight_steps` and `with_steps` give the correspondence
  and transfer of the guarantee at the full public program boundary.
-/
