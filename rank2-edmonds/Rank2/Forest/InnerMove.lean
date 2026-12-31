import Rank2.Forest.Slide

/-!
# Materialize the displaced principal table of a connected query
This uses a square strip extension with one extra terminal. It is
needed only after a positive decision.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Component Bundle Transfer Pencil Code Run

abbrev Data (k : ℕ) := Both (Mat (Line k) (Line k)) (Mat (Line k) Unit)
abbrev Moving (k : ℕ) := Both (Data k) (Point k)
abbrev Input (k : ℕ) := Both (Moving k) (Point k)
abbrev Kit (k : ℕ) := Tool k k Unit

variable {k M N W F G h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {C S : Mid k K} {b : Right k K} {x : Fin k → K} {g : Gauge K}
    {p : Kit k}

def palette (C : Mid k K) (b : Right k K) : Palette k Unit Unit K :=
  ⟨C,b,fun _ => 0⟩

def desk (k : ℕ) : Desk (Input k) k Unit Unit k :=
  let c := Code.get (.seq .fst (.seq .fst .fst) : Code (Input k) (Mat (Line k) (Line k)))
  let r := Code.get (.seq .fst (.seq .fst .snd) : Code (Input k) (Mat (Line k) Unit))
  ⟨.snd,fun i => match i with
    | .core p q => c p q
    | .terminal p q => r p q
    | .frozen _ => .lit false,
    c,fun i j => _root_.Sum.elim (c i) (r i) j⟩

theorem ready (hC : Small g h C) (hb : Small g h b) (hh : 2 ≤ h) (x : Fin k → K) :
    Open g (desk k) (((C,b),x),0) (palette C b) 0 (Function.Embedding.refl _) 4 h h := by
  have hc : Delivers g (desk k).west (((C,b),x),0) C 4 h :=
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hC
  have hr : Delivers g
      (Code.get (.seq .fst (.seq .fst .snd) : Code (Input k) (Mat (Line k) Unit)))
      (((C,b),x),0) b 4 h := Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hb
  refine ⟨Cost.snd _ (fun _ => (height_zero g).trans hh),?_,hc,?_⟩
  · rintro (⟨i,j⟩|⟨i,j⟩|v)
    · exact hc i j
    · exact hr i j
    · exact (Gives.zero ..).weaken (by decide) hh
  · rintro i (j|j)
    · exact hc i j
    · exact hr i j

def shift (p : Kit k) : Code (Moving k) (Landing k k Unit) :=
  .keep (.tab fun _ => .lit false)
    ((desk k).slide (Function.Embedding.refl _) (.seq .fst .snd) p)

def restore (k : ℕ) : Code (Landing k k Unit) (Data k) :=
  .pair (.matrix (Code.get (.seq .snd (.seq .snd .fst))))
    (.matrix fun i j => Code.get (.seq .snd (.seq .snd .snd)) i (.inr j))

def move (p : Kit k) := Code.seq (shift p) (restore k)

def work (k M N W : ℕ) := k*3+slideW k M N W + (matCost (k*2) (k*2) 4 + matCost (k*2) 1 4)

def peak (M N F G h : ℕ) := jumpH M N F G h + ceilingH M h h

theorem move_ok (hC : Small g h C) (hb : Small g h b) (hh : 2 ≤ h)
    (hx : Stage.Bounded g h x) (hp : Works p M N W F G) (hs : Resolves C (scales x) S) :
    Cost g (move p) ((C,b),x) (advance C S,moveR C S b) (work k M N W) (peak M N F G h) := by
  have he : Aligned (palette C b) 0 (palette (advance C S) (moveR C S b)) x :=
    ⟨S,by rw [sub_zero]; exact hs,rfl⟩
  have hm : Measured (palette C b) 0 g h :=
    ⟨fun _ => (height_zero g).trans hh,hC,hb⟩
  have hy := (ceiling hm hp.west (by rw [Fintype.card_unit]; exact hp.pos.trans_le hp.le) h).bound _ _ he hx
  have hf : Cost g (.seq .fst .snd : Code (Input k) (Point k)) (((C,b),x),0) x 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hx⟩
  obtain ⟨z,hz,hr⟩ := (ready hC hb hh x).slide hf hp he (by simp) hy
  have h₀ : Cost g (.tab fun _ => .lit false : Code (Moving k) (Point k))
      ((C,b),x) 0 (k*3) h := by
    rw [show k*3 = Fintype.card (Fin k)*(1+2) by simp]
    exact Cost.table fun _ => (Cost.lit _ _ false).weaken le_rfl hh
  have ha : Delivers g (Code.get (.seq .snd (.seq .snd .fst) :
      Code (Landing k k Unit) (Mat (Line k) (Line k)))) z (advance C S) 4 (ceilingH M h h) := by
    intro i j
    exact ⟨(hr.west i j).meets,(hr.west i j).small⟩
  have hd : Delivers g (fun i j => Code.get (.seq .snd (.seq .snd .snd) :
      Code (Landing k k Unit) (Mat (Line k) (Palette.East k Unit))) i (.inr j))
      z (moveR C S b) 4 (ceilingH M h h) := by
    intro i j
    exact ⟨(hr.east i (.inr j)).meets,(hr.east i (.inr j)).small⟩
  have ht : Cost g (restore k) z (advance C S,moveR C S b) (matCost (k*2) (k*2) 4 + matCost (k*2) 1 4)
      (ceilingH M h h) := by
    have hu := hd.pack
    have hv := ha.pack
    simp only [Line,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit] at hu hv
    exact ⟨(pair_meets hv hu).weaken (by omega) (by omega),hy.core,hy.right⟩
  exact ⟨(seq_meets (keep_meets h₀.run hz) ht.run).weaken le_rfl
    (by unfold peak jumpH; omega),ht.weaken le_rfl (show ceilingH M h h ≤ peak M N F G h
      from Nat.le_add_left ..) |>.low⟩

end Rank2.Forest.Inner
