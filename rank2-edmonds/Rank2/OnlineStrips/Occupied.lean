import Rank2.OnlineStrips.Shield
import Rank2.OnlineStrips.Header

/-! Each active row block receives an executable version of its
logical turn. The source flags and labels only appear in equations. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

open Frame
variable [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    [Address I] [Address T] [Listing T] [Numbered T] [Ranked T]
    {r : Renovate Y Z e q} {l : Stands A Y e} {y : Bank A I (Line m)}
    {u : Bank A (I ⊕ T) (Line m)}

def turns (m c : ℕ) := c+64+160*16*limit (32*m)

abbrev Agent (A : Wire) (t : Turn I (Line m) T) (c b : ℕ) :=
  ∀ (g : Guard (Source A t)) (l : Labels t.Past (Line m))
    (_ : Range t.Next) (_ : 0 < Fintype.card t.Next)
    (_ : Fintype.card (I ⊕ T) ≤ 2*m) (_ : Address.span (I ⊕ T) ≤ 16*(m+1))
    (_ : Listing.fee T ≤ 16)
    (_ : Inputs g.spec.r c b) (_ : ∀ i j, EC (g.spec.y i j) c b)
    (_ : ∀ i j, EC (g.spec.z i j) c b) (_ : 5*b+1600 ≤ c),
    FF (t.update l g.spec.r g.spec.y g.spec.z) (turns m c) 0

@[macro_inline] def operator (t : Turn I (Line m) T) : Agent A t c b := by
  intro g l d he hn hc hf x v w h
  have ha : Fintype.card t.Next ≤ 2*m := (inside_bound _ _).trans hn

  have hs' : Address.span t.Next ≤ 32*m := by
    change Address.span (I ⊕ T) ≤ _
    omega
  have hj : Fintype.card (Line m) = 2*m := by simp [Line,mul_comm]
  exact brief t g (32*m) 16 d he (by omega) hs' (by omega)
    (show 2*m ≤ 32*m by omega) (by omega) l x v w h (show 1+1+1 ≤ 32 by decide) hf
@[macro_inline] def conduct {s : Turn I (Line m) T} {R : Program.Input A s.Past (Line m)}
    {L : Labels s.Past (Line m)} (t : Turn I (Line m) T) (hs : t=s)
    (l : Labels s.Past (Line m)) (hl : l=L)
    (d : Range s.Next) (he : 0 < Fintype.card s.Next)
    (hn : Fintype.card (I ⊕ T) ≤ 2*m) (hc : Address.span (I ⊕ T) ≤ 16*(m+1))
    (hf : Listing.fee T ≤ 16)
    (x : Inputs R c b) (v : ∀ i j, EC (y i j) c b) (w : ∀ i j, EC (u i j) c b)
    (h : 5*b+1600 ≤ c) : FF (s.update L R y u) (turns m c) 0 := by
  let op := Eq.mp (congrArg (fun s => Agent A s c b) hs) (operator t)
  refine Eq.mp (congrArg (fun i => FF (s.update i R y u) (turns m c) 0) hl) ?_
  exact Guard.call (P:=fun g : Source A s => Inputs g.r c b →
      (∀ i j, EC (g.y i j) c b) → (∀ i j, EC (g.z i j) c b) →
      FF (s.update l g.r g.y g.z) (turns m c) 0)
    (fun g x v w => op g l d he hn hc hf x v w h) ⟨R,y,u⟩ x v w

@[macro_inline] def visible (x : Layout Y) (a : Option (Ref Y)) : Support m :=
  fun i => match a with
    | none => false
    | some o => zone x.physical o.root i

theorem visible_ok (x : Layout Y) (a : Option (Ref Y)) :
    visible x a = Y.portion (a.map Ref.idx) := by
  cases a with
  | none => rfl
  | some o => exact funext (fun i => o.part x.valid i)

@[macro_inline] def arrangeTurn (x : Layout Y) (z : Layout Z) (j : Ref Z)
    (v : Columns (Sum.elim e q)) (a : Option (Ref Y))
    (ha : a.map Ref.idx = r.source j.idx) :
    {t : Turn I (Line m) T // t = r.atNode j.idx} := by
  let ei (i : I) := v.value (.inl i)
  let qt (k : T) := v.value (.inr k)
  let old := Space.block (visible x a)
  let now := Space.block (zone z.physical j.root)
  have ho : old = Space.block (Y.portion (r.source j.idx)) := by
    unfold old
    rw [visible_ok,ha]
  have hn : now = Space.block (Z.forest.set j.idx) :=
    congrArg Space.block (funext fun i => j.part z.valid i)

  have hh : ∀ i, old i = true → now i = true := by
    rw [ho,hn]
    exact (r.atNode j.idx).keeps
  refine ⟨⟨ei,qt,old,now,hh⟩,?_⟩
  have h₁ : ei = e := funext fun i => v.correct (.inl i)
  have h₂ : qt = q := funext fun i => v.correct (.inr i)
  simp only [Renovate.atNode,h₁,h₂,ho,hn]
end Rank2.OnlineStrips
