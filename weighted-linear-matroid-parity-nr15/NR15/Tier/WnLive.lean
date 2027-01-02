import NR15.Tier.WnPages
import NR15.Tier.WnIndexed
import NR53.TieLabSparseOperator
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical Packing
open Phys.Bands Wedge.Spin.Fold Phys.Reader Branched Branched.Reduce
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j t e : ℕ}
  {κ κ' : Replace.Packet F} {lit : Mem Bool} {g h : Fin n → Bool}
  {x : Postorder.Job F} {δ : Postorder.Split.Table}

open Old Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [NeZero n]
  {H₀ : Form F (Fin n → F)} {file : File F} {vs : Fast.Ranges} {bit : ℕ → Bool}
local notation "r₀" => Old.replay τ file H₀

theorem Uniform.keyedAt (q : Uniform g file.tape vs.1 bit)
    (v : Sparse.Listed n a file vs) : KeyedAt r₀ g file.count bit := by
  intro i k t e d x y u z
  obtain ⟨l,b,f⟩ := v.good.partition.inside e
  obtain ⟨l',b',f'⟩ := v.good.partition.inside d
  have h := q.apart _ b _ b' _ _ f f' z u
  subst l'
  have j := i.isLt.trans_eq v.width.symm
  have p := v.good.hit l b k f.1 f.2 _ j (by rw [v.value e];exact x)
  have p' := v.good.hit l b t f'.1 f'.2 _ j (by rw [v.value d];exact y)
  exact p.symm.trans p'

theorem Uniform.band (q : Uniform g file.tape vs.1 bit)
    (v : Fast.Good file vs) (e : k < vs.1.1) :
    Band r₀ g file.count (cut vs.1 k) (cut vs.1 (k+1)) := by
  refine ⟨(v.partition.step _ e).le,v.partition.upper e,?_⟩
  exact fun o u t o' u' t' => q.flat _ e _ _ ⟨u,t⟩ ⟨u',t'⟩

theorem Uniform.margin (q : Uniform g file.tape vs.1 bit)
    (v : Fast.Good file vs) (μ : Fin n → Prop) (i : Fin n) :
    ∃ k ≤ vs.1.1, ∃ t, Margin r₀ g μ file.count (cut vs.1 k) t i :=
  pick_margin v.partition.zero v.partition.last (fun _ h => q.band v h) μ i

end NR15.Radius
