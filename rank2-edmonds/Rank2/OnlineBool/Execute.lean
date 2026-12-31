import Rank2.OnlineBool.Select
import Rank2.OnlineBool.Inverse
import Rank2.OnlineBool.Load
import Rank2.Online.Program

/-! Execute the Boolean subprogram with a computed modulus. The
selection and preparation loops are run inside this call. The chosen
modulus is independent of both the input field and the entries. -/
set_option autoImplicit false
namespace Rank2.OnlineBool
open Online Internal Internal.BoolMM Internal.Cut
variable {K : Type} [Field K] [DecidableEq K] {m c a N : ℕ} {q : Product m}

noncomputable def exactCode (q : Product m) : Product m :=
  letI : Fact (modulus m).val.Prime := ⟨(modulus_ok m).1⟩
  execute (modulus m).val q

theorem reserve {p w w' x y : ℕ} (hw : Internal.Finite.price p + w ≤ w')
    (hc : 1 ≤ c) (hx : Credit N c a w x) (hy : y ≤ 128*p^2+32) :
    Credit N c a w' (y+x) := by
  have he : p^2 + 1 + w ≤ w' := (Nat.add_le_add_right (price_low p) _).trans hw
  have hm : Credit N c 0 (p^2+1) y := by
    unfold Credit
    have h₁ := rate_large (N+(p^2+1))
    have h₂ : p^2+1 ≤ c*(p^2+1) := Nat.le_mul_of_pos_left _ hc
    apply hy.trans
    exact (show 128*p^2+32 ≤ (p^2+1)*16384 by omega).trans
      (Nat.mul_le_mul (by omega) h₁)
  have h₃ := hm.plus hx
  exact h₃.extend (by rw [zero_add];gcongr) (by omega)

@[macro_inline] def invoke (e : EC q c a) (x : Storage (request m) K) :
    Run (Storage (Edges m) K) :=
  let r := modulus m
  letI : Fact r.val.Prime := ⟨(modulus_ok m).1⟩
  let f := field r.val
  let u := @e.run (ZMod r.val) f.val inferInstance (fun _ => 0) x
  ⟨u.val,(r.work+f.work+32)+u.work,0⟩

theorem invoke_ok (e : EC q c a) (hc : 1 ≤ c) (h : K → ℕ)
    {x : Storage (request m) K} {y : request m K} (hx : Rep N (request m) x y) :
    Sim N c a (Edges m) (invoke e x) ((exactCode q).run h y) := by
  let _ : Fact (modulus m).val.Prime := ⟨(modulus_ok m).1⟩
  have hn := execute_stat (modulus m).val h q y
  obtain ⟨hv,hw,hp⟩ := hn
  have hu := e.ok (K:=ZMod (modulus m).val) (height none) (N:=N) (x:=x) (y:=y) hx
  simp only [invoke,exactCode]
  rw [field_ok (p:=(modulus m).val)]
  have ht := modulus_cost m
  have hf := field_cost (p:=(modulus m).val)
  refine ⟨?_,hp.symm,reserve hw hc hu.paid (by omega)⟩
  rw [hv]
  exact hu.rep.mono (Nat.add_le_add_left ((Nat.le_add_left ..).trans hw) _)

@[macro_inline] def kernel (e : EC q c a) (hc : 1 ≤ c) :
    EC (exactCode q) c a where
  run _ x := invoke e x
  ok h _ _ hx := invoke_ok e hc h hx
  same _ _ _ := ⟨rfl,rfl⟩

end Rank2.OnlineBool

