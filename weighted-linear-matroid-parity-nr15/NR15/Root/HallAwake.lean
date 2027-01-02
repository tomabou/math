import NR15.Root.HallInterval

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

def Awake (V H : Finset ℕ) (e : ℕ → Role I F) (i : ℕ) :=
  ∃ j ∈ V ∩ H, (e i).area = (e j).area

open Classical in
def litSlots (V H : Finset ℕ) (e : ℕ → Role I F) :=
  V.filter (fun i => Awake V H e i)

def litAxes (V H : Finset ℕ) (e : ℕ → Role I F) :=
  (litSlots V H e).biUnion (fun i => (e i).area)

theorem lit_iff : i ∈ litSlots V H e ↔ i ∈ V ∧ Awake V H e i := by classical exact mem_filter

theorem keep_lit (u : i ∈ litSlots V H e) (v : j ∈ V) (m : (e j).area = (e i).area) :
    j ∈ litSlots V H e := by
  obtain ⟨k,b,z⟩ := (lit_iff.mp u).2
  exact lit_iff.mpr ⟨v,_,b,m.trans z⟩

variable (r₀ : Raw K h ρ S U R V e)
include r₀

theorem Raw.from_lit (g : Light R V (logical K e (incoming e)) H)
    (dag : Triangle H (V ∩ H) (logical K e (incoming e)))
    (p : i ∈ V) (q : j ∈ V) (z : Awake V H e j)
    (l : i < j) (d : Disjoint (e i).area (e j).area)
    (u : Unseen (domain e i) (weight e i) x) :
    ∀ l ∈ (e j).area, (K *ᵥ x) l = 0 := by
  obtain ⟨n,s,w⟩ := z
  obtain ⟨a,t⟩ := r₀.nonempty p
  have v {k} := r₀.between (k:=k) p q l (fun h => disjoint_left.mp d t (h ▸ t))
  refine r₀.across p q d ?_ u
  intro k b h m c y
  rcases r₀.reuse g s c (y.trans w) with e'|e'
  · exact r₀.late g dag p (mem_inter.mpr ⟨c,e'⟩) (v c y) (y.symm ▸ d) b h
  have r := r₀.late g dag p s (v (mem_inter.mp s).1 w.symm) (w ▸ d) b h
  simp only [logical,Tilt.col,patchRow,y,w,e'] at r ⊢
  exact r

theorem Raw.dark (m : i ∈ V) (n : ¬ Awake V H e i) :
    Disjoint (e i).area (litAxes V H e) := by
  rw [litAxes,disjoint_biUnion_right]
  intro j p
  obtain ⟨s,t⟩ := lit_iff.mp p
  obtain ⟨k,q,d⟩ := t
  have u : i ≠ j := fun y => n ⟨k,q,by rw [y,d]⟩
  rcases r₀.split _ (r₀.sub m) _ (r₀.sub s) u with z|⟨_,_,z⟩
  · exact z
  exact False.elim (n ⟨k,q,((r₀.valid _ m).link (r₀.valid _ s) z).1.trans d⟩)

end NR15.Root.Hall
