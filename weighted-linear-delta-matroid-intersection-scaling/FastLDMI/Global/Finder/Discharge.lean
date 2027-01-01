import FastLDMI.Global.Finder.Neutral
import FastLDMI.Arms.Signal

/-! # Two-probe criterion in independent endpoint coordinates on a singular support -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


variable {E : Matrix U V K} {s : Finset U}

omit [DecidableEq V] [DecidableEq U] in
theorem dot_mv (E : Matrix U V K) (f : V → K) (z : U → K) :
    (E *ᵥ f) ⬝ᵥ z = f ⬝ᵥ (z ᵥ* E) := by
  rw [dotProduct_comm,dotProduct_mulVec,dotProduct_comm]

theorem probe_forward (c : Conormal E s P) (n : f k = 1) (d : r k = 0)
    (alt : Alt B) (test : Tests (fuse k f B * P) k r) :
    separated (gram E B) s (E *ᵥ f) (E *ᵥ r) := by
  intro z m u v
  rw [dot_mv] at u v
  let x := Sum.elim (z ᵥ* E) (-(B *ᵥ (z ᵥ* E)))
  have h : On P x := by
    refine c.on m.1 rfl (fun i j => ?_)
    change E i ⬝ᵥ (-(B *ᵥ (z ᵥ* E))) = 0
    rw [dotProduct_neg,← gram_mv,m.2 i j,neg_zero]
  have a := h.map (fuse k f B)
  rw [fuse,←mulVec_mulVec] at a
  have y : Y k (basis (fan k f) *ᵥ slide B *ᵥ x) = 0 := by
    rw [fan_Y n,slide_mv]
    exact ⟨u,0,by rw [zero_smul]; exact add_neg_cancel _⟩
  have w : r ⬝ᵥ X k (basis (fan k f) *ᵥ slide B *ᵥ x) = 0 := by
    rw [fan_X d,slide_mv]; exact v
  rw [fuse] at test
  have b := test _ a y w
  rw [mulVec_mulVec] at b
  have p := unit_iff.mp ((basis_iso (fan_unit n)).mul (slide_iso
    (show Alt B from by assumption))).unit _ b
  exact c.independent _ m.1 (congrArg pos p)

theorem probe_reverse (c : Conormal E s P) (n : f k = 1) (d : r k = 0)
    (test : KernelTest (gram E B) s (E *ᵥ f) (E *ᵥ r)) :
    Tests (fuse k f B * P) k r := by
  rintro _ ⟨x,rfl⟩ y w
  rw [fuse,← mulVec_mulVec,← mulVec_mulVec] at y w ⊢
  rw [fan_Y n,slide_mv] at y
  rw [fan_X d,slide_mv] at w
  obtain ⟨t,a,m⟩ := y
  change B *ᵥ pos (P *ᵥ x) + mom (P *ᵥ x) = a • f at m
  obtain ⟨z,v,h⟩ := c.position _ ⟨x,rfl⟩
  have o := c.momentum _ ⟨x,rfl⟩
  have p : f ⬝ᵥ (z ᵥ* E) = 0 := by rw [← h]; exact t
  have q : r ⬝ᵥ (z ᵥ* E) = 0 := by rw [← h]; exact w
  rw [←dot_mv] at p q
  obtain ⟨e,j,_⟩ := test _ a 0 v p q (fun i b => by
    rw [zero_smul,add_zero]
    change mv (gram E B) z i = _
    rw [gram_mv,← h]
    have g := congrArg (E i ⬝ᵥ ·) m
    dsimp only at g
    rw [dotProduct_add,o i b,add_zero,dotProduct_smul] at g
    exact g)
  rw [e,zero_vecMul] at h
  rw [j,zero_smul,h,mulVec_zero,zero_add] at m
  rw [pos_mom (y := 0) h m,mulVec_zero,mulVec_zero]

end
end FastLDMI.Global.Finder
