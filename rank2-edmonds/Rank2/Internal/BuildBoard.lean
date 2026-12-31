import Rank2.Internal.StartBoard

/-! The buffer constructor given a rejected tuple. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Pencil Transfer Surface BoolMM
open Bridge (Twin Side)
open Bridge.Storage (free)

abbrev Body (d m : ℕ) :=
  Both (Panel.Data d m) (Both (Point m) (Both (MatrixW m) (MatrixW m)))
abbrev Decided (d m : ℕ) := Both (Body d m) (Panel.Receipt m)

variable {m d w h b j L : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C : Mid m K} {z : Fin d → K} {c : Fin m → K}
    {k : Fin m} {T : Ticket m} {s : Names m}
    {M : Library d m} {H : Polynomial ℕ}

def body (z : Fin d → K) (k : Fin m) (c : Fin m → K) (A C : Mid m K) : Body d m K :=
  (Panel.data z (leaves k) k (face A k),c,A,C)

structure Fit (g : Gauge K) (b : ℕ) (z : Fin d → K) (k : Fin m)
    (c : Fin m → K) (A C : Mid m K) : Prop where
  bound : 2 ≤ b
  alphabet : Stage.Alphabet g b z
  coords : Stage.Bounded g b c
  smallA : Small g b A
  smallC : Small g b C
  front : Low g b (TableW m) (face A k)
  center : Hub A k
  prime : Prime (face A k) (leaves k)
  live : ∀ i ∈ leaves k, c i ≠ 0

def pretest (o : Fin m) (M : Library d m) : Code (Body d m) (Panel.Receipt m) :=
  .seq .fst (Panel.initial o M)

def begin (d m L : ℕ) : Code (Decided d m) (Buffer d m L) :=
  let P : Code (Decided d m) (Panel.Data d m) := .seq .fst .fst
  let R : Code (Decided d m) (Both (Point m) (Both (MatrixW m) (MatrixW m))) :=
    .seq .fst .snd
  .pair (.pair (P.seq .fst)
    (.pair (Panel.anchor P) (.pair (R.seq .fst) (Read.layout m))))
    (.pair (Panel.plans P (.seq (.seq .snd .snd) .snd))
      (.pair (openBook L ((R.seq .snd).seq .snd)) (openBook L ((R.seq .snd).seq .fst))))

def beginW (m L : ℕ) := 16 + m*8 + Panel.plansW m + 2*openW m L

namespace Fit
variable (hc : Fit g b z k c A C)
include hc

omit [DecidableEq K] in
theorem low : Low g b (Body d m) (body z k c A C) :=
  ⟨⟨hc.alphabet.2,fun _ => trivial,trivial,hc.front⟩,hc.coords,hc.smallA,hc.smallC⟩

theorem pretest_ok (o : Fin m) (hm : BoolMM.Correct M w H) :
    Yields g (pretest o M) (body z k c A C) (Panel.Verdict A k (face A k))
      (Panel.initialW m w) (max b (Panel.peak b)) := by
  have hp := (Peek.arg (A := Body d m) g (body z k c A C)).left
  have hv : Panel.View g b b .arg (Panel.data z (leaves k) k (face A k))
      z (leaves k) k (face A k) := ⟨Peek.arg ..,hc.alphabet,hc.front⟩
  have ha := Panel.initial_ok hv (fun _ hi _ hj => (hc.center.face hi hj).symm) o hm
  exact (Yields.seq (Cost.fst (B := Panel.Data d m)
    (D := Both (Point m) (Both (MatrixW m) (MatrixW m))) hc.low.1 (c,A,C)) ha).weaken
      (by omega) le_rfl

theorem begin_ok (hd : Draft (face A k) (leaves k) s) (L : ℕ) :
    ∃ T : Ticket m, T.sites = s ∧ T.Valid (face A k) (leaves k) ∧
      Cost g (begin d m L) (body z k c A C,true,true,s)
        (pack z k c T (Panel.roots T) (start L A C)) (beginW m L) (max b (Panel.peak b)) := by
  have hp := Peek.fst (A := Body d m) (B := Panel.Receipt m)
    g (body z k c A C) (true,true,s)
  have hs := (Peek.snd (A := Body d m) (B := Panel.Receipt m)
    g (body z k c A C) (true,true,s)).right.right.cost (h := 0) (fun _ => trivial)
  have hv : Panel.View g b b (.seq .fst .fst : Code (Decided d m) _)
      (body z k c A C,true,true,s) z (leaves k) k (face A k) :=
    ⟨hp.left,hc.alphabet,hc.front⟩
  obtain ⟨T,he,ht,hy⟩ := hv.plans_ok hs hd hc.prime
  have hf := hv.grid.pair (hv.anchor_ok.pair ((hp.right.left.cost (h := b) hc.coords).pair
    (Read.layout_cost (A := Decided d m) g (body z k c A C,true,true,s) m)))
  have ha := open_ok (hp.right.right.left.cost (h := b) hc.smallA) hc.bound L
  have hm := open_ok (hp.right.right.right.cost (h := b) hc.smallC) hc.bound L
  exact ⟨T,he,ht,(hf.pair (hy.pair (hm.pair ha))).weaken
    (by unfold beginW; omega) (by omega)⟩

end Fit
end Rank2.Internal.Star.Board
