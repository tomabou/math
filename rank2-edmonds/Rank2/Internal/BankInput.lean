import Rank2.Internal.BankCompiler
import Rank2.GridSolver

/-! Materializing the input and extracting the support. Each supplied
scalar is fetched once, and the returned flags are all read and written
once, also in rank-only mode. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Bank
variable {K : Type} {N n p m w : ℕ} {A B : Wire}

def together {α β : Type} (s : Run α) (t : Run β) : Run (α × β) :=
  s.bind fun x => t.bind fun y => .pure (x,y)

def Ready (N : ℕ) (A : Wire) (s : Run (Device A K)) (x : A K) (w : ℕ) :=
  Agrees N A s.val x ∧ s.work ≤ fee N*w ∧ s.peak ≤ 0

theorem ready_together {v : ℕ} {a : Run (Device A K)} {b : Run (Device B K)}
    {x : A K} {y : B K} (ha : Ready N A a x w) (hb : Ready N B b y v) :
    Ready N (Both A B) (together a b) (x,y) (w+v) := by
  refine ⟨⟨ha.1,hb.1⟩,?_,max_le ha.2.2 (max_le hb.2.2 le_rfl)⟩
  rw [Nat.mul_add]
  simpa only [together,Run.bind_work,Run.pure,Nat.add_zero] using Nat.add_le_add ha.2.1 hb.2.1

theorem ready_tab {f : Fin n → Run (Device A K)} {x : Fin n → A K} (hn : n ≤ N)
    (h : ∀ i, Ready N A (f i) (x i) w) :
    Ready N (Table (Fin n) A) (Array.create f) x (n*(w+2)) := by
  have hc : Nat.card (Fin n) ≤ N := by simpa [Nat.card_eq_fintype_card] using hn
  have h' := Array.create_cost hc (w := fun _ => w) (f := f)
    (fun i => (h i).2.1) (fun i => (h i).2.2)
  refine ⟨⟨hc,fun i => ?_⟩,?_,h'.2⟩
  · rw [Array.read_create]; exact (h i).1
  · simpa using h'.1

def tile (x : Rect n p K) : Run (Device (Rect n p) K) :=
  Array.create fun i => Array.create fun j => .step (x i j)

def tileW (n p : ℕ) := n*(p*3+2)

theorem tile_ok (x : Rect n p K) (hn : n ≤ N) (hp : p ≤ N) :
    Ready N (Rect n p) (tile x) x (tileW n p) :=
  ready_tab hn fun _ => ready_tab (w := 1) hp fun _ =>
    ⟨rfl,Nat.le_mul_of_pos_left _ (fee_pos _),le_rfl⟩

def setup (a : Data n p m K) : Run (Device (Data n p m) K) :=
  together (tile a.1) (together (Array.create fun i => tile (a.2.1 i))
    (Array.create fun i => tile (a.2.2 i)))

def setupW (n p m : ℕ) :=
  tileW n p + (m*(tileW n 2+2)+m*(tileW 2 p+2))

theorem setup_ok (a : Data n p m K) (hn : n ≤ N) (hp : p ≤ N) (hm : m ≤ N)
    (ht : 2 ≤ N) : Ready N (Data n p m) (setup a) a (setupW n p m) :=
  ready_together (tile_ok _ hn hp)
    (ready_together (ready_tab hm fun _ => tile_ok _ hn ht)
      (ready_tab hm fun _ => tile_ok _ ht hp))

def extract (z : Device (Both Index (Mask m)) K) : Run (ℕ × Support m) :=
  together (Run.step z.1) (Run.tab fun i => z.2.read i)

theorem extract_ok {z : Device (Both Index (Mask m)) K} {x : ℕ × Support m}
    (hz : Agrees N (Both Index (Mask m)) z x) :
    Run.Meets (extract z) x (fee N*(1+3*m)) 0 := by
  have hc : Nat.card (Fin m) ≤ N := hz.2.1
  have ht := Nat.size_le_size hc
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at ht
  refine ⟨Prod.ext hz.1 (funext hz.2.2),?_,?_⟩
  · simp only [extract,together,Run.bind_work,Run.step,Run.pure,Run.tab,
      Array.read_cost,Nat.card_eq_fintype_card,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
      smul_eq_mul,Nat.add_zero]
    unfold fee
    nlinarith
  simp [extract,together,Run.step,Run.pure,Run.tab,Array.read_cost]

end Rank2.Bank
