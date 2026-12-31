import Rank2.OnlineLocal.TestColumn
import Rank2.OnlineLocal.IterateCode
import Rank2.Online.Descend

/-! All potentially queried coordinates are enumerated once per
extension step. Its target array alone has at least as many cells as
the product of the row and column sets in the compact test problem. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Border
open Online Reach
variable {m d a b c : ℕ} {J : Type} [Fintype J] [Address J] {e : Tools d m}

omit [Address J] in
theorem mass_matrix {I : Type} [Fintype I] {A : Wire} (f : I → J → Code A Scalar) :
    EC.Pays (Code.matrix f) (Fintype.card I*Fintype.card J) := by
  intro K _ _ h x
  simp only [Code.matrix,Code.run,Run.tab]
  rw [show Fintype.card I*Fintype.card J =
    ∑ _ : I, Fintype.card J by simp]
  apply Finset.sum_le_sum
  intro i _
  exact (card_mass (fun j => ((f i j).run h x).work)).trans (Nat.le_add_right ..)

theorem slots_paid (e : Tools d m) (k : Line m) (hj : Fintype.card J ≤ m*2) :
    EC.Pays (Reach.next e J k) (Fintype.card (Place m J)) := by
  rw [show Fintype.card (Place m J) = Fintype.card (Line m)*Fintype.card J
    from Fintype.card_prod _ _]
  apply EC.Pays.last
  unfold store
  intro K _ _ h x
  apply (Nat.mul_le_mul_left _ hj).trans
  rw [← line_size m]
  exact ((mass_matrix _).left _) K h x

theorem next_paid (e : Tools d m) (k : Line m) (J : Type) [Fintype J] [Address J] :
    EC.Pays (Reach.next e J k) 1 := by
  apply EC.Pays.last
  unfold store
  intro K _ _ h x
  have hm := Nat.zero_lt_of_lt k.1.isLt
  have hz : 1 ≤ Fintype.card (Line m) := by rw [line_size];omega
  exact hz.trans ((EC.Pays.tab _).right K h x)

@[macro_inline] def scan (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (l : List (Place m J)) (hc : a+b+256 ≤ c) :
    EC (Internal.Frag.seekList (Reach.test e) (trial e) (fallback d m J) l) c 7 :=
  descendList (P:=fun r => EC (Internal.Frag.seekList (Reach.test e) (trial e)
    (fallback d m J) r) c 7)
    (fun _ => (backup d m J).mono (by omega) le_rfl)
    (fun i _ ih => (EC.cond (testAt (e:=e) v s i hc)
      (fun _ => tryAt (e:=e) v s i (by omega)) ih (by omega)).pad) l

@[macro_inline] def prepareAt (s : EC e.solve c b) (J : Type) (hc : 128 ≤ c) :
    EC (Reach.prepare e J) c (b+84) := by
  let t : EC (project e.solve) c (b+64) := projected s hc
  emit_ec [t]

variable [Listing J]

@[macro_inline] def nextAt (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (k : Line m) (hj : Fintype.card J ≤ m*2)
    (he : Listing.fee J ≤ 1) (hc : a+b+256 ≤ c) :
    EC (Reach.next e J k) (c+5) (b+128) := by
  let r := Listing.make (I:=Place m J) ()
  let u : EC (Reach.seek e J) c 7 := (scan (e:=e) v s r.val hc).relabel (by
    simp only [r,Listing.order,Reach.seek,First.search])
  let x := (EC.pair .snd ((prepareAt (e:=e) s J (by omega)).seq u)).seq
    ((storeAt k).mono (by omega) le_rfl)
  have hfee : Listing.fee (Place m J) ≤ 5 := by
    change 3+Listing.fee J+1 ≤ 5
    omega
  exact (x.fund _ (Survey.listing _) (slots_paid e k hj)).mono (by omega) (by omega)

end Rank2.OnlineLocal.Border
