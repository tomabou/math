import GMP.Outer.Params

/-! # Uniform checked syntax of the layer policy -/

namespace GMP.Outer

open GMP.Cost GMP.Reduction.ArrayCode

variable {E F : Type} [Field F] [DecidableEq F]
variable {n ℓ : E → ℕ}

theorem exprPositive : Expr F atLeastOne := by certify_cost

theorem checkedHigh (hn : View F n) (hl : View F ℓ) :
    Checked F (fun z => keep z (high (n z) (ℓ z))) := by
  unfold high
  apply letKeep
  · exact .idx .add hn (.lit .index 1)
  have out : View F (fun z : E × ℕ => (ℓ z.1,z.2,0,false)) :=
    .pair (.comp (.fst .arg) hl) (.pair (.snd .arg) (.lit (.pair .index .bit) (0,false)))
  exact .value (.comp (.save (.pair .index (.pair .index (.pair .index .bit))) out)
    (.split .fst .arg))

theorem checkedIntermediate (hn : View F n) (hl : View F ℓ) (u code : ℕ) :
    Checked F (fun z => keep z (intermediate u code (n z) (ℓ z))) := by
  have test : ReadFlag F (fun z : Interval => quotaTest u z.1 z.2) := exprQuota u
  have first := checkedBisect hn (test.focus (.pair hn hl))
  have rest : Checked F (fun z : E × ℕ => keep z.1
      (Cost.bind (atLeastOne z.2) fun cap => ret (ℓ z.1,cap,code,false))) := by
    apply letKeep
    · exact .input (.snd .arg) exprPositive
    have out : View F (fun z : (E × ℕ) × ℕ => (ℓ z.1.1,z.2,code,false)) :=
      .pair (.comp (.fst (.fst .arg)) hl)
        (.pair (.snd .arg) (.lit (.pair .index .bit) (code,false)))
    exact .value (.comp (.save (.pair .index (.pair .index (.pair .index .bit))) out)
      (.split (.comp .fst .fst) .arg))
  exact Checked.pipe first rest

theorem checkedNear (hn : View F n) (hl : View F ℓ) :
    Checked F (fun z => keep z (near (n z) (ℓ z))) := by
  have rest : Checked F (fun z : E × ℕ => keep z.1
      (Cost.bind (Cost.mul (ℓ z.1) (ℓ z.1)) fun sq =>
        Cost.bind (Cost.div (n z.1) sq) fun b =>
        Cost.bind (atLeastOne b) fun cap =>
        Cost.bind (Cost.add b 2) fun y =>
        Cost.bind (power 10000 y) fun target =>
        Cost.bind (Cost.le target z.2) fun packed =>
        ret (ℓ z.1,cap,3,packed))) := by
    apply letKeep
    · exact .idx .mul (.comp (.fst .arg) hl) (.comp (.fst .arg) hl)
    apply letKeep
    · exact .idx .div (.comp (.fst (.fst .arg)) hn) (.snd .arg)
    apply letKeep
    · exact .input (.snd .arg) exprPositive
    apply letKeep
    · certify_cost
    apply letKeep
    · exact .input (.snd .arg) (exprPower 10000)
    apply letKeep
    · certify_cost
    let T := ((((((E × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × Bool
    have left : Move F (fun z : T => z.1.1.1.1.1.1.1) := by certify_cost
    have out : View F (fun z : T => (ℓ z.1.1.1.1.1.1.1,z.1.1.1.2,3,z.2)) :=
      .pair (.comp (by certify_cost) hl)
        (.pair (by certify_cost) (.pair (.lit .index 3) (.snd .arg)))
    exact .value (.comp (.save (.pair .index (.pair .index (.pair .index .bit))) out)
      (.split left .arg))
  exact Checked.pipe (checkedBits hn) rest

theorem checkedConfigure (hn : View F n) (hl : View F ℓ) :
    Checked F (fun z => keep z (configure (n z) (ℓ z))) := by
  unfold configure
  apply branchKeep
  · exact .input (.pair hn hl) (exprWithin 1 8)
  · exact checkedHigh hn hl
  apply branchKeep
  · exact .input (.pair hn hl) (exprWithin 3 13)
  · exact checkedIntermediate hn hl 128 1
  apply branchKeep
  · exact .input (.pair hn hl) (exprWithin 999 2000)
  · exact checkedIntermediate hn hl 160 2
  exact checkedNear hn hl

end GMP.Outer
