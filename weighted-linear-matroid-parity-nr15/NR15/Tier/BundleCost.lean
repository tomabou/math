import NR15.Tier.Bundle

/-! End-to-end work for one sparse bundle, including its projection. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Sparse
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

def groupTime (x : Input F) := Layout.units (cap x)

omit [DecidableEq F] in
theorem group_budget (x : I → Input F) : Square (fun i => width (x i))
    (fun i => groupTime (x i)) := by
  refine ⟨fun _ => width_pos _,fun i => ?_⟩
  rw [← sq,← Real.rpow_natCast]
  have e : (1:ℝ) ≤ width (x i) := by exact_mod_cast width_pos (x i)
  apply le_trans (Real.rpow_le_rpow_of_exponent_le e (by norm_num : ((2:ℕ):ℝ) ≤ 5/2))
  exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (cap_le _)) (by norm_num)

variable (x : I → Input F) (n : I → ℕ) (L : I → Mem Ids)
  (r : ∀ i, Ready (x i) (n i) (L i))
  (len : ∀ i j, j < n i → (L i j).1 ≤ width (x i))

include r len in
theorem paid_pack :
    Paid F (fun i => (x i,n i,L i)) (fun i => (pack (x i) (n i) (L i)).raw)
      (fun i => groupTime (x i)) := by
  let a := fun i => (x i,n i,L i)
  let T := fun i => groupTime (x i)
  let U := fun i => (width (x i):ℝ)
  let p := Paid.input (F := F) (a := a) (T := T)
  let N := fun i => (even (x i)).pairs
  have g := group_budget x
  have u : Budget U := Budget.of_nat (fun i => width_pos (x i))
  have count (i) : (n i:ℝ)*U i ≤ T i := (g.grid i (r i).count le_rfl).2.2
  have l (i j) (h : j < n i) : ((L i j).1:ℝ) ≤ U i := Nat.cast_le.mpr (len i j h)
  let inputs := (p.fst.thenFixed (show Fixed F (fun z : Input F => limit z) by circuit)
    g.budget).pair p.snd
  have c := inputs.seq (paid_collect N n L g.budget u count l true)
  have f := inputs.seq (paid_flags N n L g.budget u count l)
  exact p.fst.pair (p.snd.fst.pair (c.fst.pair f))

include r len in
theorem paid_bundle (a : I → Mem ℕ) :
    Paid F (fun i => ((x i,n i,L i),a i))
      (fun i => bundle (x i) (n i) (L i) (a i)) (fun i => groupTime (x i)) := by
  have w : Layout.Fits (fun i => pack (x i) (n i) (L i)) (fun i => cap (x i)) :=
    ⟨fun i => (r i).valid,fun i => (r i).span,fun i => (r i).block⟩
  exact ((Paid.input.fst.seq (paid_pack x n L r len)).pair Paid.input.snd).seq (w.emit a)

end NR15.Tier.Builder
