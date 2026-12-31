import Rank2.UniformForest.EmitPorts

set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

namespace Ports

variable {z₂ : Bank A (Line m) (Line m)}

variable {routes : Routes Y}


/-- Retain the raw marks for building the protection list on later visits. -/
structure Annex (book : Archive Y) where
  layout : Layout Y
  early : Envelopes Y
  middle : Batch book.routes
  seen : book.second = second early
  sent : book.third = results middle

structure Snapshot (Y : Memory m p) where
  source : Guard (Archive Y)
  ledger : Ledger source.spec
  annex : Annex source.spec

noncomputable def Snapshot.view (v : Snapshot Y) := v.source.spec

open UniformDense

@[macro_inline] def bindLog (j : Archive Y) (z : Ledger j) (a : Annex j) : Snapshot Y :=
  ⟨Guard.wrap j,Eq.mp (congrArg Ledger (Guard.spec_wrap j).symm) z,
    Eq.mp (congrArg Annex (Guard.spec_wrap j).symm) a⟩

theorem view_bind (j : Archive Y) (z : Ledger j) (a : Annex j) : (bindLog j z a).view = j :=
  Guard.spec_wrap j

@[macro_inline] def summarize (l : Layout Y) (a : Envelopes Y) (u : Batch routes)
    (hn : Fintype.card (Route routes) ≤ m) : Run (Snapshot Y) :=
  let x := fill (fun i => Run.step (badgeAt a i) 96)
  let r := (Compact.build (emit l u)).run
  let z : Ledger (log a u) :=
    ⟨⟨x.val,by
      intro i
      dsimp only [x]
      rw [Measure.value]
      exact badgeAt_eq a i⟩,r.val,
      (Compact.valid (emit l u)).val.trans (packed_log l a u),hn⟩
  ⟨bindLog (log a u) z ⟨l,a,u,rfl,rfl⟩,x.work+r.work+64,max x.peak r.peak⟩

abbrev summarizing (m : ℕ) := fillW m 96 + (m*m*192+16) + 64

theorem summarized (l : Layout Y) (a : Envelopes Y) (u : Batch routes)
    (hn : Fintype.card (Route routes) ≤ m) :
    Post (summarize l a u hn) (summarizing m) 0 (fun z => z.view = log a u) := by
  have hx := fill_ok (f:=fun i => Run.step (badgeAt a i) 96)
    (P:=fun _ _ => True) (w:=96) (b:=0) (fun _ => ⟨trivial,le_rfl,le_rfl⟩)
  have hr := Compact.valid (emit l u)
  exact ⟨view_bind _ _ _,Nat.add_le_add_right (Nat.add_le_add hx.work hr.work) 64,
    max_le hx.peak hr.peak⟩

@[macro_inline] def finalize (l : Layout Y) (a : Envelopes Y) (u : Batch routes)
    (hn : Fintype.card (Route routes) ≤ m) :
    FF' (Flow.label (A:=A) (log a u)) Snapshot.view c (2+summarizing m+1) := by
  have hp := summarized l a u hn
  rw [← hp.val]
  exact FF'.charge (summarize l a u hn) ⟨hp.work,Nat.eq_zero_of_le_zero hp.peak⟩
    (FF'.label (view:=Snapshot.view) (summarize l a u hn).val)

end Ports
end Queue
end Rank2.UniformForest
