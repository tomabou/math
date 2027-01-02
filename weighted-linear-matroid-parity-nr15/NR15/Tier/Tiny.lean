import NR15.Tier.Fresh
/-! A component with no black rows consists of one original pair.
No call to either solver is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew NR53.Wedge NR53.Branched NR15.Root.Tags NR53.Front
open Finset Matrix NR15.Tier.Stream SignedTerminal Trim
open NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F}

def tiny : Output := (2,tab (0,fun _ => 0) 2 fun i =>
  (if i = 0 then 0 else 1,fun _ => 0))

def seed : Saved F := ((fun _ => ((0,fun _ => 0),0),fun _ _ => 0,fun _ _ => 0),
  blank,(2,tab 0 2 fun i => i+1),fun _ => 0,fun _ => 0)
def smallSave (x : Hand F) : Saved F :=
  ((ledger x tiny,(seed (F:=F)).1.2),(seed (F:=F)).2)

theorem tiny_empty {p : ℕ} (hp : p = 1) (i : Fin tiny.1) :
    labels p tiny i = ∅ ↔ i.val = 0 := by
  subst p
  change Fin 2 at i
  dsimp only [SignedTerminal.labels,tiny]
  rw [tab_in _ _ i.isLt]
  simp only [eq_empty_iff_forall_notMem,Sparse.mem_touch]
  simp
  constructor
  · intro h
    have b := h 0
    split at b <;> first | assumption | omega
  intro b k; simp [b]

theorem tiny_bij {p : ℕ} (hp : p = 1) :
    Function.Bijective (labels p tiny) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Fintype.card_fin,Fintype.card_finset,Fintype.card_fin,hp];rfl⟩
  intro i j e
  have a := tiny_empty hp i
  rw [e,tiny_empty hp] at a
  have b : i.val < 2 := i.isLt
  have c : j.val < 2 := j.isLt
  exact Fin.ext (by omega)

theorem tiny_compact (u : pairs x = 1) :
    Compact x (smallSave x) tiny.1 := by
  have s (k : Axis x) : Center (palette (smallSave x)).1 (spot x k) := by
    have v : (number x k).val < 2 := by simpa [u] using (number x k).isLt
    exact ⟨_,v,tab_in _ _ v⟩
  refine ⟨fun i j e => (number x).injective (Fin.ext (Nat.add_right_cancel e)),
    fun _ => Nat.succ_ne_zero _,?_,fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,
    fun _ _ h => (h rfl).elim,fun _ _ h => (h rfl).elim,fun _ k _ => Or.inl (s k)⟩
  intro i
  have e : i.val < 2 := i.isLt
  have b : i.val < 2*pairs x := by rw [u];omega
  refine ⟨(number x).symm ⟨_,b⟩,?_⟩
  rw [spot,Equiv.apply_symm_apply]
  exact (tab_in 0 (fun i => i+1) e).symm

variable {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n} {f : Axis x ↪ Fin n}
  {C Y : Matrix (Fin n) (Fin n) F} {u W : Fin n → Fin n → F} {a : Alt Y}
  {raw : Selection (pairs x) → Channel F (Fin n)}

theorem Site.tiny (h : Site x X ρ j f) (s : Wire.Reader.Shelved X ρ C)
    (z : rows x = 0) : pairs x = 1 := by
  classical
  obtain ⟨_,_,_,_,_,_,_,_,_,c,_⟩ := s
  have d (u : Fin n) (v : u ∈ fiber (currentPin n X) j) : Level.row X n u = false := by
    obtain ⟨i,rfl⟩ := (h.original u).mpr v
    apply Bool.eq_false_iff.mpr
    intro b
    have r := (mem_selected x _).mp ((h.side_iff i).mp b)
    unfold rows at z
    omega
  obtain ⟨u,v,w⟩ := (c.sound.order.parts j h.home).thin.small d
  have b : univ.image f ⊆ ({u,v} : Finset (Fin n)) := by
    intro k t
    obtain ⟨l,_,rfl⟩ := mem_image.mp t
    simpa using w (f l) (h.member l)
  have e := (card_le_card b).trans (card_insert_le _ _)
  rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,card_singleton] at e
  obtain ⟨i,_⟩ := (h.original j).mpr h.home
  have := i.1.isLt
  omega

end NR15.Tier.Deal
