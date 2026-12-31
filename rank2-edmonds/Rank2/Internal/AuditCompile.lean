import Rank2.Internal.AuditEntries

/-! A single finite tree for each program. Its branches test fields only.
In particular, even decisions on dynamic indices are resolved by the
earlier zero tests which could make these indices depend on the input. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit

def compile : {A B : Wire} → Code A B → Fragment A B
  | _,_,.arg,_,a => .ret a
  | _,_,.fst,_,a => .ret a.1
  | _,_,.snd,_,a => .ret a.2
  | _,_,.seq p q,n,a => (compile p n a).bind fun k _ z => compile q k z
  | A,_,.keep p q,n,a =>
    (compile p n a).bind fun k e z => compile q k (relabel e A a,z)
  | A,_,@Code.pair _ B _ p q,n,a =>
    (compile p n a).bind fun k e z =>
      (compile q k (relabel e A a)).bind fun _ u w => .ret (relabel u B z,w)
  | _,_,.lit b,_,_ => .literal b (.ret 0)
  | A,_,.op o p q,n,a =>
    (compile p n a).bind fun k e z =>
      (compile q k (relabel e A a)).bind fun _ u w => .binary o (u z) w (.ret 0)
  | _,_,.isZero p,n,a =>
    (compile p n a).bind fun _ _ z => .split z (.ret true) (.ret false)
  | _,_,.flag b,_,_ => .ret b
  | A,_,.cond p q r,n,a =>
    (compile p n a).bind fun k e z =>
      if z then compile q k (relabel e A a) else compile r k (relabel e A a)
  | _,_,.number i,_,_ => .ret i
  | A,_,.plus p q,n,a =>
    (compile p n a).bind fun k e z =>
      (compile q k (relabel e A a)).bind fun _ _ w => .ret (z+w)
  | A,_,.minus p q,n,a =>
    (compile p n a).bind fun k e z =>
      (compile q k (relabel e A a)).bind fun _ _ w => .ret (z-w)
  | A,_,.le p q,n,a =>
    (compile p n a).bind fun k e z =>
      (compile q k (relabel e A a)).bind fun _ _ w => .ret (decide (z ≤ w))
  | _,_,@Code.addr _ _ _ i,_,_ => .ret i
  | _,_,.toNat p,n,a => (compile p n a).bind fun _ _ z => .ret z.val
  | _,_,@Code.bounded _ d p b,n,a => (compile p n a).bind fun _ _ z =>
    .ret (if hz : z < d then ⟨z,hz⟩ else b)
  | A,B,.read p q,n,a =>
    (compile p n a).bind fun k e z =>
      (compile q k (relabel e A a)).bind fun _ u w => .ret (relabel u B (z w))
  | A,_,@Code.write _ B _ _ p q r,n,a =>
    (compile p n a).bind fun k e z =>
      (compile q k (relabel e A a)).bind fun k' u w =>
        (compile r k' (relabel (u ∘ e) A a)).bind fun _ v b =>
          .ret (Function.update (relabel (v ∘ u) (Table _ B) z) w b)
  | _,_,@Code.tab _ _ _ _ p,_,a => tableF (fun i => compile (p i)) _ a

variable {A B : Wire} {K : Type} [Field K] [DecidableEq K]

set_option maxHeartbeats 800000 in
theorem compile_sound (p : Code A B) (h : K → ℕ) : Sound h p (compile p) := by
  induction p with
  | arg | fst | snd | flag | number | addr =>
    intro n x a; rw [Code.run,compile]; exact Tree.Valid.ret rfl
  | seq p q hp hq =>
    intro n x a; rw [Code.run,compile]
    apply (hp n x a).bind
    intro k e y z he hz
    rw [← hz]; exact hq _ y z
  | @keep A B C p q hp hq =>
    intro n x a; rw [Code.run,compile]
    apply (hp n x a).bind
    intro k e y z he hz
    simpa only [Both,relabel,relabel_comp,he,hz] using hq k y (relabel e A a,z)
  | @pair A B C p q hp hq =>
    intro n x a; rw [Code.run,compile]
    apply (hp n x a).bind
    intro k e y z he hz
    have hq' := hq k y (relabel e A a)
    rw [relabel_comp,he] at hq'
    apply hq'.bind
    intro k' u y' w hu hw
    apply Tree.Valid.ret
    change (relabel y' B (relabel u B z),relabel y' C w) = (_, _)
    rw [relabel_comp,hu,hz,hw]
  | lit b =>
    intro n x a
    simp [compile,Code.run,Tree.Valid,Tree.run,Within,Run.Meets,Run.pure,Run.step,relabel]
  | @op A o p q hp hq =>
    intro n x a; rw [Code.run,compile]
    apply (hp n x a).bind
    intro k e y z he hz
    have hq' := hq k y (relabel e A a)
    rw [relabel_comp,he] at hq'
    apply hq'.bind
    intro k' u y' w hu hw
    change y z = _ at hz
    change y' w = _ at hw
    have huv : y' (u z) = y z := congrFun hu z
    simp [Tree.Valid,Tree.run,Within,Run.Meets,Run.pure,Run.step,relabel,huv,hz,hw]
  | isZero p hp =>
    intro n x a; rw [Code.run,compile]
    apply (hp n x a).bind
    intro k e y z he hz
    change y z = _ at hz
    simp [Tree.Valid,Tree.run,Within,Run.Meets,Run.pure,Run.step,relabel,hz]
    split <;> simp_all
  | @cond A B p q r hp hq hr =>
    intro n x a; rw [Code.run,compile]
    apply (hp n x a).bind
    intro k e y z he hz
    change z = _ at hz
    refine Tree.Valid.trans ?_ Within.skip
    rw [←hz]
    split
    · simpa only [relabel_comp,he] using hq k y (relabel e A a)
    · simpa only [relabel_comp,he] using hr k y (relabel e A a)
  | @plus A p q hp hq | @minus A p q hp hq | @le A p q hp hq =>
    intro n x a; rw [Code.run,compile]
    apply (hp n x a).bind
    intro k e y z he hz
    have hq' := hq k y (relabel e A a)
    rw [relabel_comp,he] at hq'
    apply hq'.bind
    intro k' u y' w hu hw
    change z = _ at hz
    change w = _ at hw
    rw [←hz,←hw]
    exact Tree.Valid.ret rfl
  | toNat p hp | bounded p _ hp =>
    intro n x a; rw [Code.run,compile]
    apply (hp n x a).bind
    intro k e y z he hz
    change z = _ at hz
    rw [←hz]; exact Tree.Valid.ret rfl
  | @read A B I p q hp hq =>
    intro n x a; rw [Code.run,compile]
    apply (hp n x a).bind
    intro k e y z he hz
    have hq' := hq k y (relabel e A a)
    rw [relabel_comp,he] at hq'
    apply hq'.bind
    intro k' u y' w hu hw
    change w = _ at hw
    rw [←hw]
    apply Tree.Valid.ret
    rw [relabel_comp,hu]
    exact congrFun hz w
  | @write A B I _ p q r hp hq hr =>
    intro n x a; rw [Code.run,compile]
    apply (hp n x a).bind
    intro k e y z he hz
    have hq' := hq k y (relabel e A a)
    rw [relabel_comp,he] at hq'
    apply hq'.bind
    intro k' u y' w hu hw
    have hr' := hr k' y' (relabel (u ∘ e) A a)
    rw [relabel_comp,← Function.comp_assoc,hu,he] at hr'
    apply hr'.bind
    intro k'' v y'' b hv hb
    change w = _ at hw
    apply Tree.Valid.ret
    rw [relabel_update,relabel_comp,← Function.comp_assoc,hv,hu,hz,hw,hb]
    rfl
  | tab p hp =>
    intro n x a; rw [compile]
    exact tableF_sound h hp n x a

end Rank2.Audit
