import NR53.RivalLoom
import NR53.ExtractPossible
import NR53.ExtractFaithful

/-! An ordinary group or pure pair in the representation consumes one
distinct terminal owner. Its key is read from the very same allocation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
namespace Extract
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N}

section
variable {r : ℕ} {L T : Selection r} {V : Selection x.r}
  {e : ↥L ≃ ↥(loose x.r x.k)} {u : ↥L → Fin N}

section
variable {Y : Set (Fin N)} {G : Finset H}

theorem Allocation.used_le (h : Allocation R S a ι)
    (sub : ∀ i ∈ Y, R.ofAxis i ∈ G)
    (g : x.pureChoices y = {j | pureAt a (j,false) ∈ Y})
    (c : x.picked y = d.pos ⁻¹' Y) :
    (x.used d y).card ≤ G.card := by
  refine le_trans ?_ (card_image_le (f:=R.hub) (s:=G))
  apply card_le_card_of_injOn (ι ∘ Sum.swap)
  · intro j m
    rcases j with j|j
    · obtain ⟨i,v,rfl⟩ := mem_image.mp (inl_mem_disjSum.mp m)
      have t : i ∈ x.picked y := (mem_filter.mp v).2
      rw [c] at t
      exact mem_image.mpr ⟨_,sub _ t,congrArg Prod.fst (h.axis i)⟩
    · have t : j ∈ x.pureChoices y := (mem_filter.mp (inr_mem_disjSum.mp m)).2
      rw [g] at t
      exact mem_image.mpr ⟨_,sub _ t,congrArg Prod.fst (h.direct j false)⟩
  · intro i _ j _ t
    simpa using congrArg Sum.swap (h.separate t)

end

/-! A regular virtual choice confined to a prescribed set of top parts
gives an ordinary challenger with distance at most four times its size. -/
section
variable {G : Finset H} {z : x.Index d}
  {φ : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1}

theorem Allocation.near [Fintype U] (h : Allocation R S a ι)
    (v : Loom.Describes x d z a φ) (sub : T ⊆ L)
    (m : ∀ i, singlesAt a (e i) = u i)
    (q : ∃ v, Mix (virtuals R) (S ∩ ↑G) v ∧ testAxes (matrixForm D.form) (removed u T) v ≠ 0) :
    x.Nearby T.card (4*G.card) := by
  obtain ⟨Y,k,r⟩ := (virtual_sets R (S ∩ ↑G) (removed u T)).mp q
  have g : Function.Injective (R.port Y) :=
    fun i j e => Sum.inr.inj (r.1 (a₁:=.inr i) (a₂:=.inr j) e)
  have t := Front.ports_balanced g
  have c : ∀ i ∈ Set.range (R.port Y), R.ofAxis i ∈ S := by
    rintro _ ⟨i,rfl⟩
    rw [R.port_tag]; exact (k _ i.1.property).1
  rw [← carry_count (e := e) sub]
  refine v.nearby D.form (T:=carry e T) carry_sub (G:={j | pureAt a (j,false) ∈ Set.range (R.port Y)})
    (h.options c t) ?_ (fun z g u => h.used_le ?_ g u)
  case refine_2 =>
    rintro _ ⟨i,rfl⟩
    rw [R.port_tag]
    exact (k _ i.1.property).2
  rw [carried m,h.support_eq c t]
  have w : (↑(removed u T) : Set (Fin N)) ∪ Set.range (R.port Y) =
      Set.range (injectPorts R (removed u T) Y) := by
    ext i
    constructor
    · rintro (b|⟨j,rfl⟩)
      · exact ⟨.inl ⟨i,b⟩,rfl⟩
      · exact ⟨.inr j,rfl⟩
    · rintro ⟨i|i,rfl⟩
      · exact .inl i.property
      · exact .inr ⟨i,rfl⟩
  rw [w]
  exact r.2

end

end

end Extract

end NR53.Recovery
