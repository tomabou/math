import Rank2.OnlineThin.Walk
import Rank2.OnlineThin.Charge

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J]
    {h : ℕ} [Field K] [DecidableEq K] {g : Gauge K} {x : A K}
    {s : Finset J} {P : Matrix s I K} {r : ℕ} {Y : B K}
    {q : Finset J → Code A B}

abbrev basisCost := 65536

noncomputable def present (i : J) : Code (Both A (Answer I J)) Flag :=
  Large.anyAll (fun j => entries (i,j))

omit [Fintype J] [DecidableEq J] [Address J] in
theorem present_ok (i : s) :
    Large.Tests (present i) (height g) (x,r,P)
      (i ∈ nonzero (actualFlags P)) (Fintype.card I*9+1) 0 := by
  refine (Large.anyAll_spec (P:=fun j => actualFlags P (i,j) = true)
    (fun j => ⟨_,Iff.rfl,entries_meets x r P g (i,j)⟩)).iff ?_
  simp [nonzero]

noncomputable def mark (s : Finset J) (q : Finset J → Code A B) :
    Code (Both A (Answer I s)) B :=
  reserve (Fintype.card s+1)
    (walk (elem s) present (fun u => .seq .fst (q u)) (ordered Finset.univ) ∅)

omit [Fintype J] in
theorem mark_ok
    (hq : Meets ((q (selected s (actualFlags P))).run (height g) x) Y w h) :
    Meets ((mark s q).run (height g) (x,r,P)) Y
      (3*(s.card+1)+(s.card*(Fintype.card I*9+1+1)+w)) h := by
  have hf : Meets ((Code.fst (A := A) (B := Answer I s)).run (height g) (x,r,P)) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hp := seq_meets hf hq
  rw [zero_add,max_eq_right (Nat.zero_le _)] at hp
  have ht := walk_meets (q:=fun u => .seq .fst (q u)) (φ:=elem s)
    (fun i => present_ok (x:=x) (r:=r) (P:=P) (g:=g) i)
    (ordered Finset.univ) ∅ (w:=Fintype.card I*9+1) (h:=h) (b:=w) (Y:=Y) (by
      simpa only [ordered_toFinset,Finset.univ_inter,Finset.empty_union,selected] using hp)
  simpa only [mark,length_ordered,Finset.card_univ,Fintype.card_coe] using
    reserve_ok (Fintype.card s+1) ht


variable [Listing I] [Listing J]

@[noinline, nospecialize] def presentEC (i : J) (hf : Listing.fee I ≤ 64) :
    EC (present (A:=A) (I:=I) i) basisCost 128 := by
  have z : ∀ j : I, EC (entries (A:=A) (i,j)) (basisCost-Listing.fee I) 16 := by
    intro j
    unfold basisCost
    emit_ec
  exact (EC.anyAll z (by unfold basisCost;omega)).up (by omega)

@[macro_inline] def markEC (s : Finset J) (e : ∀ u, EC (q u) basisCost 1024)
    (hf : Listing.fee I ≤ 64) :
    EC (mark (I:=I) s q) basisCost 0 := by
  have hw : (Listing.make (I:=↥s) ()).work ≤ listCost 1 (Fintype.card s+1) := by
    apply (Listing.work (I:=↥s)).trans
    rw [Listing.length,Auto.feeSet]
    unfold listCost
    gcongr
    · exact limit_mono (by omega)
    omega
  refine fund (a:=1026) (fun _ => Listing.make (I:=↥s) ()) Listing.order hw Listing.peak
    (by omega) ?_ (by decide)
  intro l hl
  rw [← hl]
  exact walkEC (elem s) Subtype.val_injective
    (fun i => presentEC i hf) (fun u => EC.fst.seq (e u)) (by decide) l (by
      rw [hl]; exact nodup_ordered _)

end Rank2.OnlineThin

