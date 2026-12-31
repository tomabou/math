import NR53.WindowInstruction
import NR53.WindowSelected
import NR53.WindowExit

/-! A width is first discovered by running the search. Its final measured displacements determine both the new tree and the input of the actual move. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}

section
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
namespace Window
open Front.Look Phys.Uncut

section
variable {v : RankedGrid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
open Events (answer horizon)
variable {d₁ : ℕ}

theorem final_le (d : ℝ) (x : Job F) (K N s : ℕ) :
    fee d x K N s (extent x) ≤ total d x K N s :=
  le_add_of_nonneg_left (zero_le_one.trans (price_positive _ _ _ _ _))

theorem work_total (d : ℝ) (x : Job F) (K N s : ℕ) :
    work x ≤ total d x K N s :=
  (work_le _ _ _ _ _ _).trans (final_le _ _ _ _ _)

theorem commit_le (d : ℝ) (x : Job F) (K N s : ℕ) :
    moveTime d K N s (leftTime (Events.commit x)) ≤ total d x K N s := by
  have h := (readyWork id).budget.nonneg x
  refine le_trans ?_ (final_le d x K N s)
  exact le_trans (mono_time _ K N s
    (show leftTime (Events.commit x) ≤ 4*extent x+2 by change 2*extent x ≤ _;omega))
    (le_add_of_nonneg_left h)

def issue (x : Job F) (v : RankedGrid F) (K N s : ℕ) :=
  ((tree x,(prepare x).1.2),arguments (Events.commit x) (axes x.2) K N s v)

theorem paid_issue (e : ∀ i, Setup (X i) (V i) (K₁ i) (N₁ i) (s₁ i))
    (u : ∀ i M, Preferred (X i).2 (V i).2 (4*M+2)) (b : ∀ i, Bounded (X i)) (d : 0 < δ) :
    Paid F (fun i => session (X i) (V i) (K₁ i) (N₁ i) (s₁ i))
      (fun i => issue (X i) (V i) (K₁ i) (N₁ i) (s₁ i))
      (fun i => total δ (X i) (K₁ i) (N₁ i) (s₁ i)) := by
  let T := fun i => total δ (X i) (K₁ i) (N₁ i) (s₁ i)
  have h (i) : work (X i) ≤ T i := work_total _ _ _ _ _
  have k := (readyWork X).budget.grow h
  have a := Paid.input (F:=F)
    (a:=fun i => session (X i) (V i) (K₁ i) (N₁ i) (s₁ i)) (T:=T)
  have q := (a.fst.pair (paid_answer e u b d)).seq ((paid_instruction X).mono h)
  have g := q.snd.thenFixed fixed_control k
  have p := q.fst.pair q.snd.fst.fst.snd
  have n := a.fst.snd.fst.fst.fst.fst.fst
  exact p.pair ((a.snd.fst.pair (n.pair a.snd.snd.fst)).pair (g.pair a.snd.snd.snd))

end

/-! Read the numerical output once to supply the terminal tight subproblem and a reusable dictionary. Both are functions of the very same movement. -/
section
variable {v : Grid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph

section
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
variable {c : Cabinet F} {r₀ : Fin n → Fin n}
  {B : Matrix (Fin n) (Fin n) F} {m₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
  {y : Cabinet F × Grid F} {Y : I → Cabinet F × Grid F}

theorem paid_expose (Y : I → Cabinet F × Grid F) :
    Paid F Y (fun i => expose (Y i)) (fun i => aspect (Y i).1.1.1.1.1) := by
  let A := Cabinet F × Grid F
  have b : Budget (fun i => aspect (Y i).1.1.1.1.1) := fun _ => aspect_bound _
  have u := Fixed.var (F:=F) (X:=A)
  have w := Fixed.var (F:=F) (X:=(A × ℕ) × ℕ)
  have d := u.fst.fst.fst.fst.fst
  have j := w.fst.fst.fst.fst.fst.fst.fst.snd.fst
  have z := (j.get w.fst.snd).eq (j.get w.snd)
  have p := (w.fst.fst.snd.get (w.fst.snd.inc (.num 1))).get (w.snd.inc (.num 1))
  have m := d.fst.snd.payRect d.fst.fst (Fixed.by_test z (.lit 0) p)
    Y b (fun i => aspect_box (Y i).1.1.1.1.1)
  have e := d.paid Y b
  have a := e.fst.pair (e.snd.fst.pair (m.pair e.snd.snd.snd))
  have o := u.fst.fst.fst.paid Y b
  exact (a.pair o.fst.snd).pair o.snd

theorem paid_screen (Y : I → Cabinet F × Grid F) :
    Paid F Y (fun i => litData (expose (Y i))) (fun i => aspect (Y i).1.1.1.1.1) :=
  (paid_expose Y).seq (lit_cost _)

theorem paid_movement_events {Z : I → Cabinet F} {n₁ : I → ℕ} (d : 0 < δ)
    (e : ∀ i, Extra.Prepared (n₁ i) (Z i) (V i))
    (fit : ∀ i, Padding (Z i).1.1.1.1.1.2 (n₁ i) (K₁ i) (N₁ i) (s₁ i)) :
    ∃ Y : I → Cabinet F × Grid F,
      Paid F (fun i => arguments (Z i) (n₁ i) (K₁ i) (N₁ i) (s₁ i) (V i)) Y
        (fun i => moveTime δ (K₁ i) (N₁ i) (s₁ i) (Timeline.steps (Z i))) ∧
      ∀ i, (Y i).1 = thin (conclude (Z i)) ∧
        (∀ a, Stored (close (conclude (Z i)) a) (Y i).2) ∧
        litData (expose (Y i)) = litData (conclude (Z i)).1.1 := by
  obtain ⟨p,c,_,h⟩ := long_move_events F d
  let X := fun i => arguments (Z i) (n₁ i) (K₁ i) (N₁ i) (s₁ i) (V i)
  have q (i) : ∃ C r, Phys.Uncut.Completed (n:=n₁ i) C r (Z i) (p.run (X i)).1 ∧
      ((p.run (X i)).2:ℝ) ≤ c * moveTime δ (K₁ i) (N₁ i) (s₁ i) (Timeline.steps (Z i)) := by
    obtain ⟨U,H,inst,D,R,P,A,root,B,M,a,b,j,u,v⟩ := e i
    obtain ⟨w,⟨eq,y,k⟩,_⟩ := h (fit i) a b j u v
    change p.run (X i) = w at eq
    rw [eq]
    exact ⟨_,_,y,k⟩
  refine ⟨fun i => (p.run (X i)).1,⟨p,c,fun i => ⟨rfl,?_⟩⟩,?_⟩
  · obtain ⟨_,_,_,x⟩ := q i
    exact x
  intro i
  obtain ⟨_,_,a,_⟩ := q i
  exact ⟨a.metadata,fun l => (reused a l).1,(reused a (fun _ => 0)).2⟩

theorem paid_movement {Z : I → Cabinet F} {n₁ : I → ℕ} (d : 0 < δ)
    (e : ∀ i, Extra.Prepared (n₁ i) (Z i) (V i))
    (fit : ∀ i, Padding (Z i).1.1.1.1.1.2 (n₁ i) (K₁ i) (N₁ i) (s₁ i)) :
    ∃ Y : I → Cabinet F × Grid F,
      Paid F (fun i => arguments (Z i) (n₁ i) (K₁ i) (N₁ i) (s₁ i) (V i)) Y
        (fun i => moveTime δ (K₁ i) (N₁ i) (s₁ i) (leftTime (Z i))) ∧
      ∀ i, (Y i).1 = thin (conclude (Z i)) ∧
        (∀ a, Stored (close (conclude (Z i)) a) (Y i).2) ∧
        litData (expose (Y i)) = litData (conclude (Z i)).1.1 := by
  obtain ⟨Y,u,v⟩ := paid_movement_events d e fit
  exact ⟨Y,u.mono (fun i => moveTime_mono _ _ _ _ (Timeline.steps_le _)),v⟩

end

/-! Reset the dummy source prices, preserve the reduced stacks, and compute the terminal equality data. Only a linear pass and a rectangular pass are charged after the numerical move. -/
section
variable {I : Type*} {X : I → Job F} {V : I → Grid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
variable {c : Cabinet F} {r₀ : Fin n → Fin n}
  {B : Matrix (Fin n) (Fin n) F} {m₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
  {y : Cabinet F × Grid F} {Y : I → Cabinet F × Grid F}

def result (x : Job F) (v : Grid F) :=
  ((send x).1,control (send x).2.1,(send x).2.2,v)

theorem paid_result (X : I → Job F) (Y : I → Cabinet F × Grid F)
    (u : ∀ i, (Y i).1 = thin (conclude (Events.commit (X i))))
    (q : ∀ i, litData (expose (Y i)) = litData (conclude (Events.commit (X i))).1.1) :
    Paid F (fun i => ((tree (X i),(prepare (X i)).1.2),Y i))
      (fun i => result (X i) (Y i).2) (fun i => work (X i)) := by
  have b := (readyWork X).budget
  have w (i) : aspect (Y i).1.1.1.1.1 ≤ work (X i) := by
    rw [u]
    exact commit_area (X i)
  have a := Paid.input (F:=F)
    (a:=fun i => ((tree (X i),(prepare (X i)).1.2),Y i)) (T:=fun i => work (X i))
  have j := (a.snd.fst.pair a.fst.snd).seq (paid_close (x:=fun i => (Y i).1)
    (d:=fun i => (prepare (X i)).1.2) b (fun i => (aspect_box _).2.1.trans (w i)))
  have l := a.snd.seq (((paid_screen Y).mono w).congr q)
  refine (a.fst.fst.pair (j.pair (l.pair a.snd.snd))).congr ?_
  intro i
  rw [u]
  rfl

end

end

/-! An entire width search with its committed numerical move. The returned state is the projection of the ordinary state and the returned rectangle also stores the internal coefficients. -/
section
variable {v : RankedGrid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
open Events (answer horizon)
variable {d₁ : ℕ}

structure Equipped (x : Job F) (v : RankedGrid F) (K N s : ℕ) : Prop extends Setup x v K N s where
  width : Bounded x
  trials : ∀ M, Preferred x.2 v.2 (4*M+2)
  selected : Preferred x.2 v.2 (2*extent x)

theorem paid_send (d : 0 < δ) (u : ∀ i, Equipped (X i) (V i) (K₁ i) (N₁ i) (s₁ i)) :
    ∃ W : I → Grid F, (∀ i, Stored (send (X i)).2.1 (W i)) ∧
      Paid F (fun i => session (X i) (V i) (K₁ i) (N₁ i) (s₁ i))
        (fun i => result (X i) (W i))
        (fun i => total δ (X i) (K₁ i) (N₁ i) (s₁ i)) := by
  have e := paid_issue (fun i => (u i).toSetup) (fun i => (u i).trials)
    (fun i => (u i).width) d
  obtain ⟨Y,h,q⟩ := paid_movement (K₁:=K₁) (N₁:=N₁) (s₁:=s₁) d
    (fun i => (u i).commit (u i).width (u i).selected) (fun i => (u i).fit)
  refine ⟨fun i => (Y i).2,fun i => (q i).2.1 _,?_⟩
  have a := paid_result X Y (fun i => (q i).1) (fun i => (q i).2.2)
  exact e.seq ((Paid.input.fst.pair
    (Paid.input.snd.seq (h.mono (fun i => commit_le _ _ _ _ _)))).seq
      (a.mono (fun i => work_total _ _ _ _ _)))

theorem send_bound (d : 0 < δ) (u : ∀ i, Equipped (X i) (V i) (K₁ i) (N₁ i) (s₁ i)) :
    ∃ W : I → Grid F, (∀ i, Stored (send (X i)).2.1 (W i)) ∧
      Paid F (fun i => session (X i) (V i) (K₁ i) (N₁ i) (s₁ i))
        (fun i => result (X i) (W i))
        (fun i => ceiling δ (X i) (K₁ i) (N₁ i) (s₁ i)) := by
  obtain ⟨W,h,q⟩ := paid_send d u
  exact ⟨W,h,q.mono (fun i => bounded _ _ _ _ (u i).width)⟩

end

/-! At the initial depot there are no internal nonzero entries to reconstruct. The full rectangle is created from the input data by scalar reads, including the source row. -/
section
variable {v : Grid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → Grid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}

def blank (z : Depot F) := z.2 = fun _ => blankPile F

def initial (z : Depot F) :=
  rectangle (rows z+1) (axes z+1) (fun i j =>
    if i = 0 then z.1.1.1.2.2.2 (j-1) else z.1.1.1.2.2.1 (i-1) (j-1))

def natural (z : Depot F) := tab 0 (axes z) id

theorem blank.order (b : blank z) (t : ℕ) : Preferred z (natural z) t := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j h
    exact Fin.ext (by simpa only [natural,tab_in _ _ i.isLt,tab_in _ _ j.isLt,id] using h)
  · intro i
    rw [natural,tab_in _ _ i.isLt]
    exact i.isLt
  intro pivot
  apply Begin.flat
  intro i
  change (z.2 i.val).1 = 0
  rw [show z.2 = _ from b]
  rfl

theorem Valid.sub (a : Valid x) : rows x.2 ≤ axes x.2 := by
  obtain ⟨_,_,_,_,_,_,_,⟨n,_,_,_,_,_,_,_,_,_,_,c⟩,_⟩ := a
  rw [axes,c.length]
  exact c.stack.root.data.bound

theorem blank.starting (b : blank x.2) (a : Valid x) (o : anchored x.2) :
    Stored x.2 (initial x.2) := by
  obtain ⟨_,_,_,_,_,_,_,⟨n,U,H,inst,_,D,R,P,_,_,_,k⟩,_⟩ := a
  have r : axes x.2 = n := k.length
  have l (i : Fin n) : x.2.2 i.val = blankPile F := congrFun b i.val
  refine ⟨?_,o,?_⟩
  · rw [r]
    unfold Displays
    rw [(printed k.stack.root.data).1,(printed k.stack.root.data).2]
    have j : ∀ i : Fin n, (piles n (start x.2 0) i).2.1 = 0 := by
      intro i
      change (x.2.2 i.val).2.1 = 0
      rw [l];rfl
    have p := Uncut.seed (A:=D.B) (Wedge.home R) (piles n (start x.2 0))
      (fun i => by simp only [Wedge.home,R.own]) j
      (fun i j e => k.stack.clean i j ((home_iff _ _ _).mp e))
    refine ⟨_,_,_,_,p,?_,?_⟩
    · intro i
      rw [initial,r,rectangle_in _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)]
      simp
    intro i j e
    rw [initial,r,rectangle_in _ (Nat.succ_lt_succ e) (Nat.succ_lt_succ j.isLt)]
    have h := k.stack.root.data.mat i j
    change i.val < (start x.2 0).1.1.1.1.1.2 at e
    rw [Front.edge,ite_eq_left e] at h
    simpa using! h
  rw [r]
  intro i
  rw [l]
  exact ⟨Iff.rfl,fun _ h => False.elim ((Nat.not_lt_zero _) h)⟩

/-! Compile the entire start rectangle and control packet from the ordinary input arrays in linear time in their area. -/

end

/-! Padding, controls and table sizes are obtained by scalar arithmetic on the supplied dimensions. Any positive block size can be used. -/
section
variable {v : RankedGrid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}

def height (x : Job F) (s : ℕ) := 20*(rows x.2+1)+x.1.1.1+s*s
def columns (x : Job F) (s : ℕ) := 20*(axes x.2+1)+x.1.1.1+s*s

theorem setup (a : Valid x) (u : Stored x.2 v.1) (s : 0 < s₀) :
    Setup x v (height x s₀) (columns x s₀) s₀ := by
  have e := a.sub
  refine ⟨a,u,⟨e,?_,?_,?_,s,?_⟩,?_⟩ <;> simp only [height,columns] <;> omega

theorem equip (a : Valid x) (u : Stored x.2 v.1) (s : 0 < s₀)
    (e : Bounded x) (p : ∀ t, Preferred x.2 v.2 t) :
    Equipped x v (height x s₀) (columns x s₀) s₀ :=
  ⟨setup a u s,e,fun _ => p _,p _⟩

def sessionAt (x : Job F) (v : RankedGrid F) (s : ℕ) :=
  session x v (height x s) (columns x s) s

theorem fixed_sizes (X : I → Job F) (V : I → RankedGrid F) (s₁ : I → ℕ)
    (b : Budget T) :
    Paid F (fun i => (parts (X i),V i,s₁ i)) (fun i => sessionAt (X i) (V i) (s₁ i)) T := by
  have w := Fixed.var (F:=F) (X:=Job F × RankedGrid F × ℕ)
  have e := w.fst.snd.fst.fst.fst.fst
  have r := w.fst.fst.fst.fst
  have s := w.snd.snd
  have k := (((Fixed.num 20).times (e.snd.inc (.num 1))).inc r).inc (s.times s)
  have n := (((Fixed.num 20).times (e.fst.inc (.num 1))).inc r).inc (s.times s)
  exact (w.fst.pair ((k.pair n).pair (s.pair w.snd.fst))).paid _ b

end

end Window
end

/-! A fresh dictionary and a positive window width suffice for the first search and move. In particular no witness matrix, pivot priorities, horizons or selected widths are additional program inputs. -/
section
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s₂ : Fin n → ℤ}
namespace Window
open Front.Look Phys.Uncut
variable {v : Grid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}

def price (δ : ℝ) (x : Job F) (s : ℕ) :=
  ceiling δ x (height x s) (columns x s) s

theorem covered (δ : ℝ) (x : Job F) (s : ℕ) :
    work x ≤ price δ x s := by
  have h := logFactor_pos (extent x)
  have g : (1:ℝ) ≤ 8 * (logFactor (extent x):ℝ) := by exact_mod_cast (show 1 ≤ 8 * logFactor (extent x) by omega)
  exact (work_le _ _ _ _ _ _).trans
    (le_mul_of_one_le_left (zero_le_one.trans (one _ _ _ _ _ _)) g)

variable (a : ∀ i, Valid (X i)) (b : ∀ i, Bounded (X i)) (s : ∀ i, 0 < s₁ i)
include a b s

theorem on_grid (d : 0 < δ) (u : ∀ i, Stored (X i).2 (V i).1)
    (p : ∀ i t, Preferred (X i).2 (V i).2 t) :
    ∃ W : I → Grid F, (∀ i, Stored (send (X i)).2.1 (W i)) ∧
      Paid F (fun i => (parts (X i),V i,s₁ i)) (fun i => result (X i) (W i))
        (fun i => price δ (X i) (s₁ i)) := by
  obtain ⟨W,h,k⟩ := send_bound d (fun i => equip (a i) (u i) (s i) (b i) (p i))
  have l := (readyWork X).budget.grow (fun i => covered δ (X i) (s₁ i))
  exact ⟨W,h,(fixed_sizes X V s₁ l).seq k⟩

end Window
end

end NR53.Branched
