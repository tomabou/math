import GMP.Panels.Physical
import UMP.HIShellDecode

/-!
# Reading the witnesses of a regular physical selection

The record labels here are the finite menus of the recorded search.
A missing intermediate menu uses the zero vector. The previous tape
need not be supplied to read the final input-pair selection.
-/

namespace GMP.Panels.Menu

open UMP UMP.HI UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Shell.Chain
open Matrix Sum Finset Program
open scoped symmDiff

variable {I E J : Type} [DecidableEq I] {n r m k : ℕ} {L start : I → ℕ}
  {menu : Face.Stair.Menu I m} {g : Fin m → I} {B : Face.Stair.Table I E Bit r}
  {x : I → Selection m → E} {Z D : Finset (Fin r)}
  [AddCommGroup E] [Module Bit E]

def physical (B : Face.Stair.Table I E Bit r) (x : I → Selection m → E)
    (L : I → ℕ) (menu : Face.Stair.Menu I m) (Z : Finset (Fin r))
    (law : Law B) (cap : ∀ i, start i + L i ≤ 2*k+1)
    (tight : Complementary (2*k+1) (stage start (2*k+1)) B) :
    Physical (Layout.Index L menu) (Fin r) k where
  level := height start (2*k+1)
  active z := decide (z ∈ Z)
  contact := table B x L menu
  pair p := (grades cap p).2.2.2.2
  first p := Nat.ne_of_gt (grades cap p).2.2.1
  second p := Nat.ne_of_gt (grades cap p).1
  zero _ := rfl
  skew i j := full_skew law.skew (locate x i) (locate x j)
  tight := physical_grade x cap tight

variable [Fintype I] [Fintype J]

def address (q : J → Layout.Index L menu) (D : Finset (Fin r)) :=
  UMP.Shell.Chain.choose q (Subtype.val : ↥D → Fin r)

theorem indexing (q : J → Layout.Index L menu) (ok : Genuine g L menu)
    (nd : ∀ i j, (menu i j).Nodup)
    (pre : Prefix (fun j => (q j).1) (fun j => offset (q j))) (term : Layout.Terminal q) :
    ∃ e : J ≃ Slots (size g (decodeSupport q)),
      ∀ j, pick ok (decode_fits q ok pre term) (e j).1 (e j).2.val (e j).2.isLt = q j := by
  let Q := decodeSupport q
  have fits := decode_fits q ok pre term
  have len (i : I) : size g Q i = depthOf q i := (decode_parts q ok pre term i).2
  have upper (j : J) : offset (q j) < size g Q (q j).1 := by
    rw [len]
    exact within_depth q j
  let f : J → Slots (size g Q) := fun j => ⟨(q j).1,⟨offset (q j),upper j⟩⟩
  have inj : Function.Injective f := by
    intro i j e
    exact pre.1 (congrArg (fun t : Slots (size g Q) => (t.1,t.2.val)) e)
  have sur : Function.Surjective f := by
    rintro ⟨i,a⟩
    obtain ⟨j,hj,he⟩ := (decode_prefix q pre i a.val).mp ((len i) ▸ a.isLt)
    subst i
    exact ⟨j,Sigma.ext rfl (heq_of_eq (Fin.ext he))⟩
  refine ⟨Equiv.ofBijective f ⟨inj,sur⟩,?_⟩
  exact fun j => pick_of_record ok fits nd (q j) (upper j) (decode_get q pre j)


variable [DecidableEq J]

theorem decode (q : J → Layout.Index L menu) (ok : Genuine g L menu)
    (nd : ∀ i j, (menu i j).Nodup) (law : Law B)
    (reg : ((table B x L menu).submatrix (address q D) (address q D)).det ≠ 0) :
    Fits g menu (decodeTape q) (decodeSupport q) ∧
    (decodeSupport q).card = Fintype.card J ∧
    (boundary B x g (size g (decodeSupport q)) D (decodeSupport q)).det ≠ 0 := by
  obtain ⟨pre,top⟩ := successful_records ok law q (Subtype.val : ↥D → Fin r) reg
  have term : Layout.Terminal q := fun j last => (top j last).1
  have fit := decode_fits q ok pre term
  obtain ⟨e,he⟩ := indexing q ok nd pre term
  refine ⟨fit,(Shell.slots g _).symm.trans (Fintype.card_congr e).symm,?_⟩
  let E := e.sumCongr (e.sumCongr (Equiv.refl ↥D))
  have eq : used ok fit D ∘ E = address q D := by
    funext i
    rcases i with j|(j|z)
    · exact congrArg inl (he j)
    · exact congrArg (fun p => inr (inl p)) (he j)
    · rfl
  rw [← physical_det B x ok fit D,← det_submatrix_equiv_self E,submatrix_submatrix,eq]
  exact reg

end GMP.Panels.Menu
