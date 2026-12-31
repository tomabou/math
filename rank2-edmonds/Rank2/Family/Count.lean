import Rank2.Family.Set
import Rank2.Family.Pocket

/-! A new equation touches at most two old groups. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical

theorem Clean.stored_count (hl : Clean g h B D l) :
    l.page.stored.card + l.left = 2*m := by
  have he : l.page.stored = univ \ l.flat.toRoute.roots := by
    ext e
    simp [Page.stored,Book.page,hl.sound.slots]
  simpa [he,Book.left,Line,mul_comm] using
    card_sdiff_add_card_eq_card (subset_univ l.flat.toRoute.roots)

theorem DroppedSubset (hd : Dropped l l') :
    l.page.stored ⊆ l'.page.stored := by
  intro e he
  have hn : l.recs e ≠ none := Page.mem_stored.mp he
  obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp hn
  change e ∈ l'.page.stored
  exact Page.mem_stored.mpr (by change l'.recs e ≠ none; rw [(hd.prior _ _ hr).1];simp)

theorem Clean.added (hl : Clean g h B D l) (hl' : Clean g h' B D l') (hd : Dropped l l') :
    (l'.page.stored \ l.page.stored).card + l'.left = l.left := by
  have := card_sdiff_add_card_eq_card (DroppedSubset hd)
  have := hl.stored_count
  have := hl'.stored_count
  omega

theorem Clean.more_dead (hl : Clean g h B D l) (hl' : Clean g h' B D l') (hd : Dropped l l') :
    l.flat.toRoute.dead ⊆ l'.flat.toRoute.dead := by
  intro i hi
  exact Route.dead_eq.mpr fun α he => Route.dead_eq.mp hi α (hl.valid.live_mono hl'.valid hd.less he)

theorem Clean.created (hl : Clean g h B D l) (hl' : Clean g h' B D l') (hd : Dropped l l') :
    l'.page.active \ l.page.active ⊆ l'.page.stored \ l.page.stored := by
  intro e he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  refine mem_sdiff.mpr ⟨l'.page.active_stored he,fun hh => ?_⟩
  have hh' : l.recs e ≠ none := Page.mem_stored.mp hh
  obtain ⟨o,ho⟩ := Option.ne_none_iff_exists'.mp hh'
  have he' : l'.page.recs e = some o := (hd.prior e o ho).1
  exact hn ((Page.at_active (u:=l.page) ho).mpr
    (fun h => (Page.at_active he').mp he (hl.more_dead hl' hd h)))

def Page.endsOf (u : Cover m) (e : T) : Ends m :=
  match u.recs e with
  | none => ⟨e,e,false⟩
  | some o => o.ends

def losses (l l' : Log m K) : Area m := univ.filter (fun j => ¬ Retains l l' j)

theorem Clean.loss (hl : Clean g h B D l) (hl' : Clean g h' B D l') (hd : Dropped l l') :
    (losses l l').card ≤ 2 * (l.left - l'.left) := by
  let V := l'.page.stored \ l.page.stored
  let f (e : T) := (l.flat.root (l'.page.endsOf e).l).1
  let t (e : T) := (l.flat.root (l'.page.endsOf e).r).1
  have hs : losses l l' ⊆ V.image f ∪ V.image t := by
    intro j hj
    by_contra hh
    apply (mem_filter.mp hj).2
    intro α
    apply (hl'.sound.rep _).mpr
    intro e o he
    cases her : l.recs e with
    | some u =>
      obtain ⟨hu,hv⟩ := hd.prior _ _ her
      cases Option.some.inj (he.symm.trans hu)
      rw [hv]
      exact (hl.sound.rep _).mp (hl.valid.axis _) _ _ her
    | none =>
      have hv : e ∈ V := by
        refine mem_sdiff.mpr ⟨Page.mem_stored.mpr ?_,fun ht => Page.mem_stored.mp ht her⟩
        change l'.recs e ≠ none
        simp [he]
      have h₁ : (l.flat.root o.ends.l).1 ≠ j := by
        intro hn
        apply hh
        exact mem_union_left _ (mem_image.mpr ⟨_,hv,by simp [f,Page.endsOf,Book.page,he,hn]⟩)
      have h₂ : (l.flat.root o.ends.r).1 ≠ j := by
        intro hn
        apply hh
        exact mem_union_right _ (mem_image.mpr ⟨_,hv,by simp [t,Page.endsOf,Book.page,he,hn]⟩)
      have nf : l.flat.root o.ends.l ≠ (j,α) := fun hu => h₁ (congrArg Prod.fst hu)
      have nt : l.flat.root o.ends.r ≠ (j,α) := fun hu => h₂ (congrArg Prod.fst hu)
      simp [Eqn.Holds,Ends.eqn,Flat.axis,nf,nt]
  have hc : V.card + l'.left = l.left := hl.added hl' hd
  have he := (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  omega

end Rank2.Local

