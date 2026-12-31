import Rank2.UniformGrid.Layout

/-! One finite algorithm for every size, including zero dimensions.
The height function only instruments arithmetic. The rank and mask
can be computed with that instrument turned off. -/
set_option autoImplicit false
namespace Rank2.UniformGrid
open UniformMM
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {m n p b C r t H : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Data n p m K} {g : Gauge K} {B : Config} {D s : ℝ}

def radius (n p m : ℕ) := max 1 (max n p + (m+m))

def evaluate (B : Config) (f : K → ℕ) (a : Data n p m K) (x : Tags m) : Run (Pick m) :=
  tick 24 <| pass (assemble f a x) fun M =>
  pass (UniformElim.run B (radius n p m) f M) fun z =>
    .step (z.1,x) 6

/-- The activity bits are copied to an ordinary output vector.
The 2m offset is removed once, after the tournament. -/
def restore (z : Pick m) : Run (ℕ × Vector Bool m) :=
  pass (fill (fun i : Fin m => Run.step (decide (z.2.get i ≠ 0)) 8)) fun v =>
    .step (z.1-2*m,v) 10

def start (m : ℕ) : Run (Tags m) :=
  fill fun _ => Run.step 0 2

def run (B : Config) (f : K → ℕ) (a : Data n p m K) : Run (ℕ × Vector Bool m) :=
  tick 16 <| pass (start m) fun x =>
  pass (search (evaluate B f a) m le_rfl x) restore

def solve (B : Config) (a : Data n p m K) : ℕ × Vector Bool m :=
  (run B (fun _ => 0) a).val

theorem evaluate_same (B : Config) (f h : K → ℕ) (a : Data n p m K) (x : Tags m) :
    Same (evaluate B f a x) (evaluate B h a x) := by
  unfold evaluate
  apply Same.tick
  apply (assemble_same a x f h).pass
  intro M
  obtain ⟨hv,hw⟩ := UniformElim.run_same B (radius n p m) M f h
  exact Same.pass ⟨hv,hw⟩ (fun _ => Same.refl _)

theorem run_same (B : Config) (f h : K → ℕ) (a : Data n p m K) :
    Same (run B f a) (run B h a) :=
  ((Same.refl (start m)).pass fun x =>
    (search_same (evaluate_same B f h a) m le_rfl x).pass (fun _ => Same.refl _)).tick _

/-- A polynomial expression in the input height and extent. -/
def limit (C N b : ℕ) := b+5 + Elim.limit (4*(2*N)) (b+5) (C*(4*(2*N)))

section Bounds
open Elim

theorem limit_mono (h : r ≤ t) (hb : b ≤ H) {G G' : ℕ} (hg : G ≤ G') :
    Elim.limit r b G ≤ Elim.limit t H G' := by
  have hv {x y : ℕ} (hx : x ≤ y) : vol r x ≤ vol t y := by unfold vol; gcongr
  have hi {x y : ℕ} (hx : x ≤ y) : invH r x ≤ invH t y := by
    unfold invH detH vol; gcongr
  have hp {x y z w : ℕ} (hx : x ≤ y) (hz : z ≤ w) : prodH r G x z ≤ prodH t G' y w := by
    unfold prodH vol; gcongr
  have ht {x y z w : ℕ} (hx : x ≤ y) (hz : z ≤ w) : multH r x z ≤ multH t y w := by
    unfold multH vol; gcongr
  have h₂ : b+2 ≤ H+2 := by omega
  have hu : uBound r (b+2) ≤ uBound t (H+2) :=
    Nat.add_le_add_right (Nat.add_le_add h₂ (ht (ht h₂ (hi h₂)) h₂)) _
  have hw := hi hu
  have hz := hp hu hw
  have hs : sBound r (b+2) G ≤ sBound t (H+2) G' :=
    Nat.add_le_add_right (Nat.add_le_add hu (hp hz hu)) _
  have hl : liftBound r (b+2) G ≤ liftBound t (H+2) G' :=
    Nat.add_le_add_right (Nat.add_le_add hw (hp hw hz)) _
  have hm : mergeBound r (b+2) G ≤ mergeBound t (H+2) G' :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hw (hp hl hz)) _) hl
  exact Nat.add_le_add (Nat.add_le_add_right (hv hb) _)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hs hm) hu) _)

end Bounds

noncomputable def fee (D s : ℝ) (n p m : ℕ) :=
  24 + (price n p m + 4 + (⌊D*(radius n p m:ℝ)^s⌋₊ + 4 + 6))

theorem evaluate_ok (he : UniformElim.Solves B C D s) (ha : Pencil.InputBound g b a)
    (x : Tags m) :
    Post (evaluate B (height g) a x) (fee D s n p m) (limit C (extent n p m) b)
      (fun z => z=(score a x.get,x)) := by
  have hn : 0 < radius n p m := by unfold radius;omega
  have hi : widthAt n m ≤ radius n p m := by unfold radius widthAt;omega
  have hj : widthAt p m ≤ radius n p m := by unfold radius widthAt;omega
  have hu : 4*radius n p m ≤ 4*(2*extent n p m) := by unfold radius extent;omega
  have hz := limit_mono hu (le_refl (b+5)) (Nat.mul_le_mul_left C hu)
  unfold evaluate fee
  apply Post.tick
  apply Post.mono (b:=max (b+5) (max (Elim.limit (4*radius n p m) (b+5) (C*(4*radius n p m))) 0))
    _ le_rfl (by unfold limit;omega)
  apply (assemble_ok ha x).pass
  rintro M ⟨hM,hx⟩
  obtain ⟨_,hv,hw,hb,_⟩ := he.run hn hi hj hM
  have ht : Post (UniformElim.run B (radius n p m) (height g) M)
      ⌊D*(radius n p m:ℝ)^s⌋₊ (Elim.limit (4*radius n p m) (b+5) (C*(4*radius n p m)))
      (fun z => z.1 = score a x.get) := ⟨hv.symm.trans hx,Nat.le_floor hw,hb⟩
  apply ht.pass
  intro z hz
  exact ⟨congrArg (fun v => (v,x)) hz,le_rfl,le_rfl⟩

omit [DecidableEq K] in
theorem restore_ok {z : Pick m} (x : Tags m) (hz : Best (score a) m x z) :
    Post (restore z) (fillW m 8+4+10) 0 (fun q =>
      q.1=Pencil.rank a (Support.all m) ∧ Pencil.First a q.2.get) := by
  have hf (i : Fin m) : Post (Run.step (decide (z.2.get i ≠ 0)) 8) 8 0
      (fun b => b=Grid.active z.2.get i) := ⟨rfl,le_rfl,le_rfl⟩
  unfold restore
  apply (fill_ok hf).pass (b':=0)
  intro v hv
  have he : v.get = Grid.active z.2.get := funext hv
  exact ⟨⟨hz.canonical.1,he.symm ▸ hz.canonical.2⟩,le_rfl,le_rfl⟩

noncomputable def bound (D s : ℝ) (n p m : ℕ) :=
  16 + (fillW m 2+4+(budget m (fee D s n p m) m+4+(fillW m 8+4+10)))

theorem complete (he : UniformElim.Solves B C D s) (ha : Pencil.InputBound g b a) :
    Post (run B (height g) a) (bound D s n p m) (limit C (extent n p m) b)
      (fun q => q.1=Pencil.rank a (Support.all m) ∧ Pencil.First a q.2.get) := by
  have hf (_i : Fin m) : Post (Run.step (0:Grid.Tag) 2) 2 0 (fun _ => True) :=
    ⟨trivial,le_rfl,le_rfl⟩
  have hh := (fill_ok hf).pass (fun x _ =>
    (search_ok (evaluate_ok he ha) m le_rfl x).pass (fun _ hz => restore_ok x hz))
  exact (hh.tick 16).mono le_rfl (by omega)

end Rank2.UniformGrid
