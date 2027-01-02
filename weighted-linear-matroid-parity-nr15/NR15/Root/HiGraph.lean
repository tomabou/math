import NR53.TourCost
import NR15.Run.Guard

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Search

structure Graph (X : Type) where
  n : X → ℕ
  seed : X → Mem ℕ
  deg : X → ℕ → ℕ
  dst : X → ℕ → ℕ → ℕ
  fee : X → ℕ → ℕ → ℕ

variable {X F : Type} [Field F] [DecidableEq F] {G : Graph X} {x : X} {i j k : ℕ}

def Graph.OK (G : Graph X) (x : X) :=
  ∀ i < G.n x, ∀ k < G.deg x i, G.dst x i k < G.n x

structure Graph.Fast (G : Graph X) (F : Type) [Field F] [DecidableEq F] : Prop where
  size : Fixed F G.n
  base : Fixed F G.seed
  degree : Fixed F (fun p : X × ℕ => G.deg p.1 p.2)
  destination : Fixed F (fun p : (X × ℕ) × ℕ => G.dst p.1.1 p.1.2 p.2)
  price : Fixed F (fun p : (X × ℕ) × ℕ => G.fee p.1.1 p.1.2 p.2)

abbrev Labels := Mem (ℕ × ℕ)
abbrev State := Labels × Mem ℕ

inductive Path (G : Graph X) (x : X) (j : ℕ) : ℕ → ℕ → Prop
  | root (lt : j < G.n x) : Path G x j j (G.seed x j)
  | step {i m k} (p : Path G x j i m) (lt : i < G.n x) (e : k < G.deg x i) :
    Path G x j (G.dst x i k) (m - G.fee x i k)

structure Tentative (G : Graph X) (x : X) (s : Labels) : Prop where
  lower : ∀ i < G.n x, G.seed x i ≤ (s i).1
  path : ∀ i < G.n x, 0 < (s i).1 → Path G x (s i).2 i (s i).1

structure Optimal (G : Graph X) (x : X) (s : Labels) : Prop extends Tentative G x s where
  upper : ∀ i < G.n x, ∀ k < G.deg x i,
    (s i).1 ≤ (s (G.dst x i k)).1 + G.fee x i k

def done (s : State) (i : ℕ) := s.2 i = 0 ∧ 0 < (s.1 i).1

structure Legal (G : Graph X) (x : X) (s : State) : Prop extends Tentative G x s.1 where
  live : ∀ i < G.n x, s.2 i = 0 ∨ s.2 i = (s.1 i).1
  past : ∀ i < G.n x, done s i → ∀ j < G.n x, s.2 j ≤ (s.1 i).1

structure Ready (G : Graph X) (x : X) (s : State) : Prop extends Legal G x s where
  closed : ∀ i < G.n x, done s i → ∀ k < G.deg x i,
    (s.1 i).1 ≤ (s.1 (G.dst x i k)).1 + G.fee x i k

def top (G : Graph X) (x : X) (s : State) := Tournament.tree (G.n x) s.2 1
def head (G : Graph X) (x : X) (s : State) :=
  Tournament.winner (G.n x) (Tournament.tree (G.n x) s.2)

def beginAt (G : Graph X) (x : X) : State :=
  (fun i => (G.seed x i,i),G.seed x)

theorem initial (G : Graph X) (x : X) : Ready G x (beginAt G x) := by
  constructor
  · constructor
    · exact ⟨fun _ _ => le_rfl, fun _ h _ => .root h⟩
    · exact fun _ _ => .inr rfl
    exact fun _ _ h => absurd h.1 h.2.ne'
  exact fun _ _ h => absurd h.1 h.2.ne'

variable {s t : State}

theorem top_le {b : ℕ} : top G x s ≤ b ↔ ∀ i < G.n x, s.2 i ≤ b :=
  (Tournament.good _ _).le_iff _

theorem maximum (w : 0 < top G x s) :
    head G x s < G.n x ∧ s.2 (head G x s) = top G x s :=
  (Tournament.good _ _).winner_ok (by
    by_contra! e
    exact w.not_ge (top_le.mpr fun _ d => by omega))

theorem Ready.complete (r : Ready G x s) (w : top G x s = 0) : Optimal G x s.1 := by
  refine ⟨r.toTentative,?_⟩
  intro i h k e
  by_cases b : 0 < (s.1 i).1
  · exact r.closed i h ⟨Nat.eq_zero_of_le_zero (top_le.mp w.le i h),b⟩ k e
  omega

def relax (G : Graph X) (x : X) (u k : ℕ) (s : State) : State :=
  let i := G.dst x u k
  let m := (s.1 u).1 - G.fee x u k
  if (s.1 i).1 < m then (store s.1 i (m,(s.1 u).2),store s.2 i m) else s

def run (G : Graph X) (x : X) (u : ℕ) (s : State) :=
  scan (s.1,store s.2 u 0) (relax G x u)

def pass (G : Graph X) (x : X) (s : State) : State :=
  let u := head G x s
  run G x u s (G.deg x u)

end Search
end NR15.Root.High
