import Rank2.Forest.LaneLoad

/-! Entry into an interval either completes the numerical phase,
or enables thin testing with zero expenditure on the interval. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Start
open Internal Space Meso Meso.Delay Code Run Circuit

variable {m n p c h t b d u : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {B : Berth m p} {r : EntranceLog n B}
    {A : Wire} {a : A K} {M : Held m n p 0 K} {single : Bool}
    {z : Fin d → K} {x : Fin m → K}

def reader (d m n p : ℕ) : Reader (Input d m n p) (Key m (Channel p) Unit) :=
  let live := Code.get (.seq (columns d m n p) .snd)
  Rebuild.reader (Code.get (.seq (tables d m n p) (.seq .snd .fst)))
    (Code.get (.seq (tables d m n p) (.seq .snd .snd))) live live

def left (d m n p : ℕ) : Bank (Input d m n p) (Fin n) (Line m) :=
  Code.get (.seq (tables d m n p) .fst)

theorem read (hd : Dense g t L C R) (hv : Small g t (R*v))
    (ht : 2 ≤ t) (z : Fin d → K) (x : Fin m → K) :
    Supplies g (reader d m n p) (input z x L C R v) (Board.place C R v v).read 4 t ∧
    Delivers g (left d m n p) (input z x L C R v) L 4 t := by
  have ha : Ref g (tables d m n p) (input z x L C R v) (L,C,R) := ⟨rfl,le_rfl,le_rfl⟩
  have hb : Ref g (columns d m n p) (input z x L C R v) (v,R*v) := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨Rebuild.supplies ?_ ?_ (hb.right.direct hv) (hb.right.direct hv) ht,
    ha.left.direct hd.left⟩
  · exact Ref.direct (ha.seq ⟨rfl,le_rfl,le_rfl⟩) hd.core
  · exact Ref.direct (ha.seq ⟨rfl,le_rfl,le_rfl⟩) hd.right

abbrev Output (d n : ℕ) : Option (Lane m p) → Wire
  | none => Point m
  | some s => s.wire d n

def Offered (B : Berth m p) (single : Bool) (g : Gauge K) (b c t h u : ℕ)
    (z : Fin d → K) (x : Fin m → K) (L : Matrix (Fin n) (Line m) K) (C : Mid m K)
    (R : EntryTable m p K) (v : Probe p K) : ∀ j : Option (Lane m p), Output d n j K → Prop
  | none, y => Stage.Bounded g (u+c+3) y ∧ Badge.Increased C L R x y
  | some s, a => s.spent = 0 ∧ s.Fits b ∧ s.Y.potential = B.state.potential ∧
      s.Y.forest.active = B.state.forest.active ∧ ∃ l, Valid s single g c t h L C R v l ∧
      a = pack s z x L C R v l

def reward (hd : 15 ≤ d) (i : Fin n) (e : Badge m p) :
    Flow (Input d m n p) (Output (m := m) (p := p) d n) :=
  (e.gain hd .fst (reader d m n p) (fun _ => left d m n p i) (.seq .snd .fst)).bind
    fun _ => .send none .arg

def rewardW (m : ℕ) := Badge.improveW 4 + m*7

def rewardH (t u c : ℕ) := max (Micro.verifyH t) (u+c+3)

theorem rewarded (hd : 15 ≤ d) (hz : Stage.Alphabet g c z)
    (hx : Stage.Bounded g u x) (ht : 2 ≤ t) (hc : c ≤ t)
    (hq : Supplies g (reader d m n p) (input z x L C R v) (Board.place C R v v).read 4 t)
    (hl : Delivers g (left d m n p) (input z x L C R v) L 4 t)
    {i : Fin n} {e : Badge m p}
    (he : e.Valid B.state.forest.active (Board.place C R v v) (pickRow L i)) :
    Arrives g (reward hd i e) (input z x L C R v)
      (Offered B single g b c t h u z x L C R v) (rewardW m) (rewardH t u c) := by
  have hZ : Ref g (.fst : Code (Input d m n p) _) (input z x L C R v) z :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hX : Ref g (.seq .snd .fst : Code (Input d m n p) _) (input z x L C R v) x :=
    ⟨rfl,le_rfl,le_rfl⟩
  have he' := Badge.gains hd hq (hZ.cost hz.2) hz.1 (by decide) ht hc
    (r := fun _ => left d m n p i) (fun _ j => hl i j) he (hX.cost hx)
  unfold reward rewardW rewardH
  refine Arrives.bind_right he' (v := 0) (b := 0) (Nat.add_zero _).le
    (max_eq_left (Nat.zero_le _)).le ?_
  intro _ y hy
  exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ hy

end Rank2.Forest.Epoch.Start
