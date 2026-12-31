import Rank2.OnlineThin.Keys

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J]
    [Field K] [DecidableEq K] {g : Gauge K} {x : A K}

noncomputable def locate : Select (Both A (Answer I J)) (Choice J) :=
  grant (Fintype.card J+1) (filterBy id present label (ordered Finset.univ) ∅)

def inspectMore (i j : ℕ) := 9*(j*i)+8*j+6

omit [DecidableEq J] [Address J] in
theorem visible (j : J) (r : ℕ) (P : Matrix J I K) :
    Large.Tests (present j) (height g) (x,r,P)
      (j ∈ nonzero (actualFlags P)) (Fintype.card I*9+1) 0 := by
  refine (Large.anyAll_spec (P:=fun i => actualFlags P (j,i) = true)
    (fun i => ⟨_,Iff.rfl,entries_meets x r P g (j,i)⟩)).iff ?_
  simp [nonzero]

theorem located (r : ℕ) (P : Matrix J I K) :
    Selects g locate (x,r,P) (fun z => z = keys (nonzero (actualFlags P)))
      (inspectMore (Fintype.card I) (Fintype.card J)) 0 := by
  let s := nonzero (actualFlags P)
  have hx : Selects g (label (A:=Both A (Answer I J)) s) (x,r,P) (fun z => z = keys s) (3*(s.card+1)+0) 0 :=
    grant_ok _ (Selects.label rfl)
  have he := filterBy_meets (q:=label (A:=Both A (Answer I J))) (φ:=id)
    (fun j => visible (g:=g) (x:=x) j r P) (ordered Finset.univ) ∅
    (b:=3*(s.card+1)+0) (h:=0) (Y:=fun z => z = keys s)
    (by simpa only [ordered_toFinset,Finset.univ_inter,Finset.empty_union,Finset.image_id] using hx)
  rw [length_ordered,Finset.card_univ] at he
  have hs := Finset.card_le_univ s
  exact (grant_ok (Fintype.card J+1) he).weaken (by unfold inspectMore; nlinarith) le_rfl

variable [Listing I] [Listing J]

@[noinline, nospecialize] def traverseFF (hi : Listing.fee I ≤ 64)
    (l : List J) (hl : l.Nodup) :
    FF (filterBy id (present (A:=A) (I:=I)) label l ∅) basisCost 0 := by
  refine descendList (P:=fun l : List J => l.Nodup → ∀ s : Finset J,
    (∀ i ∈ l, i ∉ s) → FF (filterBy id (present (A:=A) (I:=I)) label l s) basisCost 0)
    (fun _ _ s _ => labelFF s)
    (fun i l ih hl s hs => ?_) l hl ∅ (by simp)
  obtain ⟨hi',h⟩ := List.nodup_cons.mp hl
  have ht := hs i List.mem_cons_self
  have hu (j : J) (hj : j ∈ l) := hs j (List.mem_cons_of_mem _ hj)
  refine FF'.branch (presentEC i hi) (b:=0) (b':=0) (fun _ => ?_)
    (fun _ => ih () h s hu) (by decide)
  refine relabel (ih () h (Finset.cons i s ht) ?_) (by rw [Finset.cons_eq_insert];rfl)
  intro j hj
  rw [Finset.cons_eq_insert,Finset.mem_insert]
  exact fun he => he.elim (fun hh => hi' ((show j = i from hh) ▸ hj)) (hu j hj)

@[noinline,nospecialize] def locateFF (hi : Listing.fee I ≤ 64) (hj : Listing.fee J ≤ 64) :
    FF (locate (I:=I) (J:=J) (A:=A)) basisCost 0 := by
  have hw : (Listing.make (I:=J) ()).work ≤ listCost (Listing.fee J) (Fintype.card J+1) := by
    apply Listing.work.trans
    rw [Listing.length]
    unfold listCost
    gcongr
    · exact limit_mono (by omega)
    omega
  refine pay (a:=0) (fun _ => Listing.make (I:=J) ()) Listing.order hw Listing.peak
    (by omega) ?_ (by unfold basisCost;omega)
  intro l hl
  refine Eq.mp (congrArg (fun z : List J => FF
    (filterBy id (present (A:=A) (I:=I)) label z ∅) basisCost 0) hl) ?_
  exact traverseFF hi l (by rw [hl]; exact nodup_ordered _)

end Rank2.OnlineThin
