import Rank2.Internal.Docket

/-! The zero-defect case also occurs inside compressed prime bags.
The algorithm uses the spanning tree of the interaction graph. Only
its parent table is computed, the depths are used solely in proofs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Frag
open Forest (Tree)

namespace Priority
variable {m : ℕ} {V : Type} [Monoid V] {G : Web (Fin m) V}

def depth (p : Priority G) (i : Fin m) : ℕ :=
  if h : i = p.root then 0 else p.depth (p.parent i) + 1
termination_by p.rank i
decreasing_by exact (p.step i h).1

def tree (p : Priority G) : Tree (Support.all m) where
  root := p.root
  parent := Function.update p.parent p.root p.root
  depth := p.depth
  mem := rfl
  rooted := Function.update_self ..
  base := by rw [depth,dite_eq_left rfl]
  stays := fun _ _ => rfl
  up := fun i _ hi => by rw [depth,dite_eq_right hi,Function.update_of_ne hi]

theorem step_tree (p : Priority G) (i : Fin m) (hi : i ≠ p.tree.root) :
    G.edge i (p.tree.parent i) := by
  change i ≠ p.root at hi
  change G.edge i (Function.update p.parent p.root p.root i)
  rw [Function.update_of_ne hi]
  exact (p.step i hi).2

theorem edge (p : Priority G) (i j : Fin m) (h : Rect.Edge p.tree i j) : G.edge i j := by
  rcases h with ⟨rfl,hi⟩ | ⟨rfl,hj⟩
  · exact p.step_tree i hi
  · exact G.symm (p.step_tree j hj)

end Priority

namespace Docket
variable {K : Type} [Field K] [DecidableEq K] {m d h : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {need : Bool} {o : Fin m}

omit [DecidableEq K] in
theorem vanishes (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (p : Priority (system hl ha)) (hc : Rect.Clean p.tree a C b)
    (hd : Rect.Level (Rect.normal a C b)) : Vanishes a C b (Support.all m) 0 := by
  have hf := hl.framed ha
  have hh (i j : Fin m) (e : Rect.Edge p.tree i j) : hit a C b i j ≠ 0 := by
    rw [hf.hit C rfl rfl]
    exact p.edge i j e
  have hs (i j : Fin m) (e : Rect.Edge p.tree i j) :
      skewDefect (Rect.normal a C b) i j = 0 :=
    hf.edge_cancel hl rfl rfl (hh i j e)
  refine hf.vanishes ⟨fun _ hi => hf.diag hl hi,fun _ _ hi hj => hf.skew hl hi hj,
    fun i j _ _ => hd i j,?_⟩ 0
  intro i j _ _
  obtain ⟨n,h⟩ := Rect.connected p.tree i j
  refine h.rectangles (R := fun i j => skewDefect (Rect.normal a C b) i j = 0)
    (by simp [skewDefect]) hs ?_
  intro x y u v h₁ h₂ h₃ h₄ h₅
  have hi := hd.isolate (hs _ _ h₁) (hs _ _ h₂) h₃ h₄ h₅
  exact hi.cancel (hf.restrict _) (hc.edges h₁ h₂) (hd x v) (hd v x)
    (by simp) (by simp) (k := y) (l := u) (by simp) (by simp) (hh _ _ h₁) (hh _ _ h₂.symm)

def one (d : ℕ) (p : Fin m × Fin m) : Code (Docket d m) Flag :=
  .seq (Read.data (table (.arg : Code (Docket d m) _)) (rows (.arg : Code (Docket d m) _))
    ![.addr p.1,.addr p.2]) Tableau.inspect

def level (d m : ℕ) : Code (Docket d m) Flag := every (one d)

theorem level_ok (hv : Valid g h .arg (data z a C b) z a C b) :
    Tests g (level d m) (data z a C b) (Rect.Level (Rect.normal a C b))
      (Prepared.checkLevelW m) (Prepared.checkH h) := by
  have hh (p : Fin m × Fin m) :
      Tests g (one d p) (data z a C b) (defect (Rect.normal a C b) p.1 p.2 = 0)
        Prepared.checkW (Prepared.checkH h) := by
    have hs : Addresses g ![.addr p.1,.addr p.2] (data z a C b) ![p.1,p.2] := by
      intro i
      fin_cases i
      · exact (Cost.addr g (data z a C b) p.1).weaken (by decide) le_rfl
      · exact (Cost.addr g (data z a C b) p.2).weaken (by decide) le_rfl
    exact ⟨_,(hv.data_ok hs).fixed Tableau.inspect,Tableau.inspect_iff
      (a := a) (C := C) (b := b) ![p.1,p.2]⟩
  have ht := Tests.every hh
  rw [Fintype.card_prod,Fintype.card_fin] at ht
  exact ht.iff ⟨fun h i j => h (i,j),fun h p => h _ _⟩

def parents (d : ℕ) (o : Fin m) : Code (Docket d m) (Track m) :=
  .seq (.seq .fst (graph d m))
    (.seq (Queue.order o) (.write .snd (.addr o) (.addr o)))

def parentsW (m : ℕ) := graphW m+(Queue.traceW m m+3)

theorem parents_ok (hi : Admissible g h z a C b) (o : Fin m) :
    ∃ p : Priority (system hi.pairwise hi.active),
      Cost g (parents d o) (data z a C b) p.tree.parent (parentsW m) h := by
  obtain ⟨p,σ,hp,_,hc⟩ := Queue.order_ok g o hi.linked
  have hg := (graph_ok hi.low).pull (Peek.fst (A := DenseRaw d m)
    (B := Both (Face m) (Layout m)) g (normalized z a C b) (Surface.initial a C b,Surface.vector))
  have hh := (Peek.snd (A := Track m) (B := Track m) g σ p.parent).cost (low_track g p.parent)
  have ht := hh.write (Cost.addr g _ o) o
  change Cost (A := Both (Track m) (Track m)) (B := Track m) g _ _
    (Function.update p.parent o o) _ _ at ht
  subst o
  exact ⟨p,(hg.seq (hc.seq ht)).weaken le_rfl (by simp)⟩

abbrev Session (d m : ℕ) := Both (Docket d m) (Track m)

def four (d : ℕ) (p : Fin m × Fin m) : Fin 4 → SiteAddr (Session d m) m :=
  ![.addr p.1,.atIdx .snd p.1,.atIdx .snd p.2,.addr p.2]

def scan (hd : 6 ≤ d) (o : Fin m) : Code (Docket d m) (Prediction m) :=
  .keep (parents d o)
    (seek (fun p => detect .fst (four d p) hd) (fun p => give .fst (four d p) hd)
      (noWitness m))

def scanW (m : ℕ) :=
  parentsW m + (m*m*(Read.detectW 4 42 + 1) + (Read.produceW m 4 42 + (1+m*3)))

def scanH (h : ℕ) := max h (max (Read.detectH 4 h) (max (Read.produceH 4 h) 2))

theorem scan_ok (hi : Admissible g h z a C b) (o : Fin m) (hd : 6 ≤ d)
    (hl : Rect.Level (Rect.normal a C b)) :
    Yields g (scan hd o) (data z a C b) (RightAnswer need a C b) (scanW m) (scanH h) := by
  obtain ⟨p,hp⟩ := parents_ok hi o
  have hv := valid hi.low hi.bound hi.symbols
  let X := (data z a C b,p.tree.parent)
  have hf : Valid g h (.fst : Code (Session d m) _) X z a C b :=
    ⟨Peek.fst ..,hv.low,hv.inj⟩
  have hr := (Peek.snd (A := Docket d m) (B := Track m) g (data z a C b)
    p.tree.parent).cost (low_track g _)
  have hs (t : Fin m × Fin m) :
      Addresses g (four d t) X (Rect.slots t.1 (p.tree.parent t.1) (p.tree.parent t.2) t.2) := by
    intro i
    fin_cases i
    · exact (Cost.addr g (A := Session d m) X t.1).weaken (by decide) le_rfl
    · exact (hr.get t.1).weaken (by decide) le_rfl
    · exact (hr.get t.2).weaken (by decide) le_rfl
    · exact (Cost.addr g (A := Session d m) X t.2).weaken (by decide) le_rfl
  unfold scan scanW scanH
  rw [show m*m = Fintype.card (Fin m × Fin m) by simp]
  apply Yields.keep hp
  refine Yields.seek (T := Rect.fail p.tree a C b) ?_ ?_ ?_
  · exact fun t => (hf.detect_ok hd (hs t) (Rect.slots_cover _ _ _ _)).weaken le_rfl (le_max_left ..)
  · exact fun t ht => (hf.give_ok hd (hs t) (Rect.slots_cover _ _ _ _) ht).weaken
      (Nat.le_add_right ..) ((le_max_left ..).trans (le_max_right ..))
  · intro hn
    have hc : Rect.Clean p.tree a C b := fun i j => not_not.mp (hn (i,j))
    exact (zero_ok g _ (vanishes hi.pairwise hi.active p hc hl)).weaken
      (Nat.le_add_left ..) ((le_max_right ..).trans (le_max_right ..))

end Docket
end Rank2.Internal.Cut
