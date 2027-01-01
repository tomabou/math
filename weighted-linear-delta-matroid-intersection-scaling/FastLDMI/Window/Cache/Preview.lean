import FastLDMI.Window.Cache.Query

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

/-!
# Freeze the warm result before waking any unvisited group

A dormant group is tested through the complete warm tape even when
an earlier success is already known. A pin only carries the inherited
interval. Group names in this record are original hubs.
-/

structure Registry (D : Data V K) (s : State V K) (g : V → ℕ) (w : V → Record V) : Prop where
  interval : ∀ h, D.hub h = h → s.mode h ≠ .full → Interval D s g h (w h)
  latest : ∀ h, D.hub h = h → s.mode h = .off → (w h).cut = s.last

def dormant (D : Data V K) (s : State V K) (q : V → ℤ) (cut : V → ℕ) (i : V) : ℕ :=
  if s.mode i = .off then scans D q s (cut i) i else 0

def additional (D : Data V K) (s : State V K) (q : V → ℤ) (cut : V → ℕ) (h : V) :=
  ∑ j ∈ family D.hub h, (dormant D s q cut j + 1)

def headCut (C : Clerk V K) (y : Notebook V K) (keep : V → Bool)
    (w : V → Record V) := keepCut C y keep w ∘ C.now.hub

def overhead (C : Clerk V K) (z : Trace V) (D : Data V K) (s : State V K)
    (q : V → ℤ) (cut : V → ℕ) (h : V) :=
  4 + Fintype.card V * anchor C z h + additional D s q cut h

def Notebook.summary (y : Notebook V K) (C : Clerk V K) (p : Keys V)
    (w : V → Record V) (g : V → ℕ) (keep : V → Bool) (h : V) : Result (Record V) :=
  let k := y.state.mode C.now.hub h
  if C.now.hub h = h ∧ k ≠ .full then
    let r := fetch C y w g keep p h
    let m := if k = .off then
        let q := y.query C.now p g h r.value
        (⟨⟨y.state.last,q.value⟩,q.cost+steps [.read,.read,.read,.read,.read,.read,.read,
          .jump,.read,.write,.read,.write,.write]⟩ : Result (Record V))
      else ⟨r.value,steps [.read,.write]⟩
    ⟨m.value,r.cost+m.cost+steps [
      .read,.read,.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.write,
      .read,.read,.read,.jump,.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.read,
      .read,.read,.read,.jump,.read,.write,.read,.read,.jump,.read,.write]⟩
  else ⟨reset V,steps [.read,.read,.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,
      .write,.read,.read,.read,.jump,.read,.jump,.read,.jump,.read,.jump,.write,.write,.write]⟩

theorem quiet_interval (v : s.Valid M) (x : D.hub h = h) (z : s.mode h = .off)
    {a : Contact V} (b : Gold s.rank s.last (Roster.now s D) (family D.hub h) g a) :
    Interval D s g h ⟨s.last,a⟩ := by
  refine ⟨le_rfl,?_,b⟩
  intro j m l
  have e := v.star_tag ((family_mem.mp m).trans x.symm)
  exact ((v.eligible l).active ((State.has_tag e).1.trans z)).elim

theorem Warm.horizon_eq (v : Warm C z E M q c p κ n P R s y (fun i => (w i).cut))
    (x : D.hub h = h) (k : s.mode h = .off) :
    horizon D q s h (fetch C y w g keep p h).value.cut =
      additional D s q (headCut C y keep w) h := by
  rw [fetch_cut,horizon,additional]
  apply Finset.sum_congr rfl
  intro i m
  have j := family_mem.mp m
  have o := (State.has_tag (v.clean.valid.star_tag (j.trans x.symm))).1.trans k
  rw [dormant,if_pos o,headCut,Function.comp_apply,v.book.now.hub,j]

end
end FastLDMI.Gliding
