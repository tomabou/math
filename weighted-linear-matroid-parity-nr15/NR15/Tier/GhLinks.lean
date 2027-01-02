import NR15.Tier.GgCloth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}

open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
variable [DecidableEq F] {h : Plan n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
namespace Context
variable (c : Context h t part L P A₀ Θ d₀)
include c


def refs (part : Rescan.Period.Partition n) (d : Fin n → Option (Fin k))
    (x : part.Tops) : Option (Option (Fin k)) := (d x.val).map some

theorem past (j : part.Tops) (e : j ∈ part.active L) (y : Option (Fin u.1.2.1))
    (s : refs part d₀ j = some y) :
    ∃ i : Fin u.1.2.1, y = some i ∧ i.val < t ∧ (field n u i : Set (Fin n)) = cell u t j.val := by
  obtain ⟨i,r,w⟩ := Option.map_eq_some_iff.mp s
  exact ⟨i,w.symm,(c.clerk j e).past i r⟩

theorem links [NeZero n] (m : Fold u t L a) (b : t < u.1.2.1) :
    Packing.FamilyLinks (part.active L) (h.forest (some ⟨t,b⟩)) (refs part d₀) := by
  refine ⟨fun _ => alive h.laminar,?_,?_⟩
  · intro j e y s
    obtain ⟨i,rfl,r,v⟩ := c.past j e y s
    apply strictly (B:=field n u) (show i < (⟨t,b⟩ : Fin u.1.2.1) from r)
    intro k q
    exact in_field.mpr ((m.area k).mpr (c.whole.contained (c.layout.leader _ e)
      (by rw [←v];exact q)))
  · intro j e k s d y z b q
    obtain ⟨i,rfl,_,v⟩ := c.past j e y b
    obtain ⟨l,rfl,_,a⟩ := c.past k s z q
    apply apart h.laminar
    rw [←Finset.disjoint_coe,v,a]
    exact disjoint _ _ d

theorem match_key (m : Fold u t L a) (b : t < u.1.2.1) :
    Packing.Match (ports part f A) (part.active L) (color u) (h.forest (some ⟨t,b⟩))
      Sum.inl (chief u t) := by
  refine ⟨Sum.inl_injective,?_,?_,?_,?_⟩
  · intro i e
    exact inl_mem_disjSum.mpr (in_shade.mpr e)
  · intro i e
    exact mem_left.mpr (in_field.mpr ((m.area i).mpr ((c.layout.inside c.whole _).mp e)))
  · intro i e
    change (part.pin i).val = chief u t ↔ Sum.inl i ∈ lift (field n u) ⟨t,b⟩ (core n u ⟨t,b⟩)
    rw [mem_left,in_core]
    exact ⟨fun v => ⟨(m.area i).mpr ((c.layout.inside c.whole _).mp e),
      (c.layout.labels _).trans v⟩,fun q => (c.layout.labels _).symm.trans q.2⟩
  · intro j _ e
    obtain ⟨i,_,r,q⟩ := h.elected (w:=⟨t,b⟩) (lt_of_eq_of_lt e.symm j.val.isLt)
    exact ⟨i,Subtype.ext (Fin.ext ((c.layout.labels _).symm.trans (q.trans e.symm))),r⟩

end Context
end NR53.Recovery.Mid.Fir

