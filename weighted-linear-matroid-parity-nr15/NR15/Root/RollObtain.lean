import NR15.Root.RollLedger

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

variable {z₀ : Strip} {y : Vista} (st : StripAt w z₀) (vs : VistaAt w K f y)
    (g₀ : Gauged w K f Δ)
local notation "box₀" => ((z₀,y,Δ) : Lens F)
local notation "paint" => color z₀
local notation "cell₀" => localSize y

variable (sent : ∀ j ∈ w.via, rank y j < (large y).2 → sentry y (rank y j) ≠ 0)
local notation "dim" => bodyLen z₀ y

local notation "pages" => make box₀
local notation "vf" => Rack.sheet w K f
local notation "ids" => Rack.X w K f
local notation "spare" => Rack.D w K f
local notation "visible" => Rack.named w K f


local notation "pos₀" => links z₀ pages
local notation "idle₀" => stamp z₀ pages
local notation "blue₀" => seats z₀ y pages
local notation "heads₀" => heads z₀ pages
local notation "sch" => schema z₀ y pages
local notation "σ" => schema z₀ y pages (large y)
local notation "τ" => schema z₀ y pages (small y)

theorem prior_cut : Index.cut (prior box₀ i) = (cell₀ i).1 := rfl

theorem prior_ink : Index.ink (prior box₀ i) = paint i := rfl

theorem prior_table (p : j < dim i) :
    Index.table (prior box₀ i) j = bodyDot box₀ i j := tab_in _ _ p

include vs
theorem beyond (m : i ∈ w.pegs) (p : j ≠ 0) (q : (cell₀ i).1 ≤ j) :
    w.baseRow K f i j = 0 := by
  by_contra t
  exact q.not_gt (((Rack.support t).resolve_left p).2.trans_le (vs.frame _ m))

include s st p₀
theorem pale_rank (m : i ∈ w.pegs) (t : j ∈ w.via) (q : w.baseRow K f i j ≠ 0)
    (h : paint i = false) : rank y j < (cell₀ i).2 := by
  have n := (mem_Ico.mp t).1
  have l := ((Rack.support q).resolve_left (show j ≠ 0 by omega)).2.trans_le (vs.frame _ m)
  apply vs.prefix_of l
  apply (vs.shade _ t).mpr
  have z := shades s p₀ st m t q
  simpa [h] using z

include g₀ sent
theorem prior_get (m : i ∈ w.pegs) (t : j ∈ w.pegs) :
    Index.get (sch (cell₀ i)) (prior box₀ i) j = w.baseRow K f i j := by
  have low := (s.bounded _ t).1
  have n : j ≠ 0 := by omega
  rw [Index.get,ite_eq_right n,prior_cut]
  by_cases l : j < (cell₀ i).1
  case neg =>
    rw [ite_eq_right l,beyond vs m n (le_of_not_gt l)]
  have u : j ∈ w.via := mem_Ico.mpr ⟨low,l.trans_le vs.width⟩
  rw [ite_eq_left l,Index.core,prior_ink]
  change (if paint i then Index.table (prior box₀ i) j else if rank y j < (cell₀ i).2 then
    Index.table (prior box₀ i) (rank y j) else 0) = _
  cases z : paint i
  · rw [ite_eq_right (by decide : ¬false = true)]
    split
    next t =>
      have a := t.trans_le (vs.count (i:=i))
      rw [prior_table (by simp [bodyLen,z,t] : rank y j < dim i)]
      simpa [bodyDot,entry,z] using (read_out s st g₀ m (sent j u a)).trans (vs.unity j u a _ m)
    next t =>
      exact Eq.symm (by_contra fun q => t (pale_rank s p₀ st vs m u q z))
  rw [ite_eq_left rfl,prior_table (by simp [bodyLen,z,l] : j < dim i)]
  simpa [bodyDot,entry,z] using (read_out s st g₀ m n)

end NR15.Root.Roll
