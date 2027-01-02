import NR15.Tier.CmStrip
import NR53.ScanIds
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strip
open NR53 Matrix Finset Skew Skew.Fan Rack Ordinary NR53.Force NR53.Force.Panel NR53.Force.Heavy
open scoped Classical
variable {F : Type} [Field F]
  {I : Type} {x : Heavy F} {y : Ids × Ids}
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F}
  {D : Fan I (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ} {k i n : ℕ}
  {J : Type*} {T : J → ℝ}


def tally (n : ℕ) (b : Mem Bool) := (enumerate b n).1

theorem tally_eq (n : ℕ) (b : Mem Bool) : tally n b = (mask n b).ncard := by
  have u := enumerate_spec b n
  let z : Fin (enumerate b n).1 → ↥(mask n b) :=
    fun i => ⟨⟨_,(u.valid _ i.isLt).1⟩,(u.valid _ i.isLt).2⟩
  have e : Function.Bijective z := by
    constructor
    · intro i j f
      exact Fin.ext (u.inject _ i.isLt _ j.isLt (congrArg (fun k : ↥(mask n b) => k.val.val) f))
    rintro ⟨j,q⟩
    obtain ⟨i,v,r⟩ := u.all _ j.isLt q
    exact ⟨⟨i,v⟩,Subtype.ext (Fin.ext r)⟩
  rw [show (mask n b).ncard = Fintype.card ↥(mask n b) from Nat.card_eq_fintype_card,← Fintype.card_congr (Equiv.ofBijective z e),
    Fintype.card_fin]
  rfl

abbrev Candidate := ℕ × Reply

def rank (x : Heavy F) (r : Reply) :=
  (mask x.count r.2.2).ncard + (mask x.p r.2.1).ncard

def cost (v : Panel F) (r : Reply) := tally v.a r.2.2 + tally v.c r.2.1

variable [DecidableEq F]
def evaluate (x : Heavy F) (y : Ids × Ids) : Candidate :=
  let v := x.tiny y
  (cost v v.answer,x.output y v.answer)

theorem accurate (r : Ranges x y) : (evaluate x y).1 = rank x (x.query y) := by
  have e : mask x.count (x.query y).2.2 =
      r.embed '' mask (x.nr y) (x.tiny y).answer.2.2 :=
    Force.image (e:=x.toOld y) (fun _ => rfl) _
  rw [rank,e,Set.ncard_image_of_injective _ r.embed.injective]
  simp only [evaluate,cost,tally_eq]
  rfl

variable [Fintype I] [DecidableEq I]
theorem optimal (g : Fringe x D f row num B) (a : Alt B)
    (r : Ranges x y) {L : Set (Fin x.p)} {C : Set (Fin x.count)}
    (f₀ : C ⊆ Set.range r.embed) (w : Valid B D f L C) :
    (evaluate x y).2.1 = true ∧ (evaluate x y).1 ≤ C.ncard + L.ncard := by
  obtain ⟨l,_,u,p⟩ := g.layout r
  have v := p.shortest (a.pull l) (G:=L) (D:=r.embed ⁻¹' C)
    ((sub_valid u _).mpr (by change Valid B D f L (r.embed '' (r.embed ⁻¹' C));rw [Set.image_preimage_eq_of_subset f₀];exact w))
  change _ ≤ (r.embed ⁻¹' C).ncard + L.ncard at v
  rw [Set.ncard_preimage_of_injective_subset_range r.embed.injective f₀] at v
  refine ⟨(g.query_ok a r).1.mpr ⟨L,C,f₀,w⟩,?_⟩
  simpa only [evaluate,cost,tally_eq] using v

end NR15.Strip
