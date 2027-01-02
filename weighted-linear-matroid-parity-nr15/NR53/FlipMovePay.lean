import NR53.FlipLast
import NR53.RampIds
import NR53.Advanced

/-! Only live singleton coordinates need new physical prices when the dual tree changes. These writes are at distinct addresses disjoint from both legs of every real pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
section
open Finset Matrix Skew Skew.Hubs Wedge Front

section
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {j : ℕ} {N : Prices r j} {μ : Mem ℤ}

def refresh (d : Mem ℕ) (m : Mem Bool) (μ s : Mem ℤ) :=
  scan s (fun i b => if m i then store b (d i) (0 - 2*μ i) else b)

theorem refresh_away {m : Mem Bool} {s : Mem ℤ} {d : Mem ℕ} {k i : ℕ}
    (a : ∀ j < k, m j = true → d j ≠ i) : refresh d m μ s k i = s i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (if m k then store (refresh d m μ s k) (d k) (0-2*μ k)
      else refresh d m μ s k) i = _
    have g := ih (fun j t => a j (by omega))
    split
    next l => rw [store_other _ _ (a _ (by omega) l).symm,g]
    next => exact g

theorem refresh_one {m : Mem Bool} {s : Mem ℤ} {d : Mem ℕ} {k i : ℕ}
    (t : i < k) (b : m i = true) (a : ∀ j < k, m j = true → d j = d i → j = i) :
    refresh d m μ s k (d i) = -(2*μ i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (if m k then store (refresh d m μ s k) (d k) (0-2*μ k)
      else refresh d m μ s k) (d i) = _
    by_cases e : k = i
    · subst k;simp [b]
    have w := ih (by omega) (fun j l => a j (by omega))
    split
    next l =>
      rw [store_other _ _ (fun v => e (a _ (by omega) l v.symm)),w]
    next => exact w

def reset (r : ℕ) (v : Addr) (l : Answer) (μ : Mem ℤ) (x : Tableau F) : Tableau F :=
  (x.1,refresh v.2.2 l.2 μ x.2 r)

theorem Holds.reset (g : Holds A w L J S a d v l x) (t : ∀ i : Fin r, μ i.val = N.price i) :
    Holds A w N J S a d v l (Branched.reset r v l μ x) := by
  have u (k : Fin p × Bool) :
      refresh v.2.2 l.2 μ x.2 r (a.leg k).val = x.2 (a.leg k).val := by
    apply refresh_away
    intro i hi l y
    let b : ↥S := ⟨⟨i,hi⟩,(g.mask.one _).mp l⟩
    exact a.apart _ b (Fin.ext (y.symm.trans (g.names.one b)))
  refine ⟨g.names,g.mask,g.form,⟨?_,?_⟩⟩
  · intro k
    exact (congrArg₂ (·+·) (u (k,false)) (u (k,true))).trans (g.cost.pair k)
  · intro i
    change refresh _ _ _ _ _ (a.unit i).val = _
    rw [← g.names.one,← t]
    apply refresh_one i.val.isLt ((g.mask.one _).mpr i.property)
    intro j hj y e
    let b : ↥S := ⟨⟨j,hj⟩,(g.mask.one _).mp y⟩
    have l : b = i := a.inj (Fin.ext ((g.names.one b).symm.trans (e.trans (g.names.one i))))
    exact congrArg (fun i : ↥S => i.val.val) l

end

/-! A signed chart yields the actual input of both the numerical procedure and the costed pivot. No stored physical matrix is presumed. -/
section
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {l : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {N : Family F (Fin n) (Name p S)} {B : Hubs N (Name p S)}
  {e : LocalAxes J S ≃ Fin r} {place : End p S → Fin n}
  {y : Ordinary.Key F} {b : Mem ℕ} {Y : Mat F r p}

def addresses (y : Ordinary.Key F) (b : Mem ℕ) : Addr :=
  (b,y.1.1.2.1,y.2)

def install (y : Ordinary.Key F) : Tableau F :=
  (Flip.origin y.1.1,y.1.2)

variable (q : SignedChart Y e w L B place f y.1)
  (z : ∀ i : ↥S, y.2 i.val.val = (B.tip (.inr i)).val)
  (u : ∀ i : Fin p, b i.val = (place (.inl i,false)).val)
  (v : ∀ K T, Completed Y K T ↔ Completed A K T) (k : Completed A J S)
include q z u

theorem names : Names (layout (original q.toPhysical w L)) (addresses y b) := by
  refine ⟨u,?_,fun i => (z i).trans (congrArg Fin.val (q.toPhysical.tip_slot _))⟩
  intro i
  change y.1.1.2.1 (b i.val) = (place (.inl i,true)).val
  rw [u,← q.toPhysical.tip_slot,q.layout.hub]
  exact congrArg Fin.val (q.toPhysical.hub_slot (.inl i))

include v k
theorem standard (m : Masks l J S) :
    let τ := original q.toPhysical w L
    Ready A w J S L (seed y) ∧
      Source A w J S τ N.B (Front.paint n (start (seed y) 0).1.1) (seed y) ∧
      Holds A w L J S (layout τ) y.1.1.1.2 (addresses y b) l (install y) := by
  have c := capture (y:=y) (L:=L) (w:=w) ⟨Y,n,N,B,e,place,f,v,q,z⟩ k
  let τ := original q.toPhysical w L
  have r : Source A w J S τ N.B (Front.paint n (start (seed y) 0).1.1) (seed y) :=
    ⟨(recorded_basis q.toPhysical ((v _ _).mpr k)).congr v,
      fun _ => rfl,registered q z⟩
  refine ⟨c,r,names q z u,m,⟨N.B,_,r.base,Flip.init q.layout,Flip.first_count q.layout.bound⟩,?_⟩
  have a : leafPrice n (start (seed y) 0) = fun i => y.1.2 i.val :=
    funext fun i => original_base (r.filed.trace.depth i) rfl _ _ _
  exact a ▸ r.rates c

end

/-! Initialization from a normalized linear matroid parity basis. The chart, depot and address tables originate in the same charged dictionary. -/
section
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} 
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {s : State F} {y : Ordinary.Key F}

abbrev Surface (F : Type) := Depot F × Tableau F × Addr

def load (y : Ordinary.Key F) (b : Mem ℕ) : Surface F :=
  (seed y,install y,addresses y b)

structure Rooted (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (d : ℕ) (l : Answer) (x : Surface F) : Prop where
  ready : Ready A w J S L x.1
  shared : ∃ (n : ℕ) (τ : Reprice.Task (Name p S) n)
     (C : Matrix (Fin n) (Fin n) F) (s : Fin n → ℤ),
     Source A w J S τ C s x.1 ∧ Holds A w L J S (layout τ) d x.2.2 l x.2.1

/-! Both interfaces now start from the actual array computed in the initial ordinary optimization, including the recorded dual tree after coalescing. -/
section
open Launch
variable {x : Launch.Task F} {c : Fin x.1.pairs → ℤ} {I : Type*} {T : I → ℝ}

theorem paid_load (x : I → Ordinary.Key F × Mem ℕ) (b : Budget T)
    (l : ∀ i, ((x i).1.1.1.1.1:ℝ) ≤ T i) :
    Paid F x (fun i => load (x i).1 (x i).2) T := by
  have v := Paid.input (F:=F) (a:=x) (T:=T)
  have z := v.fst.pair (Front.blank_cost.empty.paid x b)
  have o := v.fst.fst.fst.seq (Flip.paid_origin _ b l)
  exact z.pair ((o.pair v.fst.fst.snd).pair
    (v.snd.pair (v.fst.fst.fst.snd.fst.pair v.fst.snd)))

def fieldAt (x : Launch.Task F) : Surface F :=
  load (Launch.prepare x).2.1 (pairTips (Launch.source x).1)

theorem Rooted.same {y : Surface F} {j : ℕ} {N : Prices r j}
    (a : Rooted A w L J S d l y) (e : N.price = L.price) : Rooted A w N J S d l y := by
  obtain ⟨⟨n,U,H,f,h,D,R,P,g,m,d',b⟩,t,τ,C,s,z,q⟩ := a
  refine ⟨⟨n,U,H,f,h,D,R,P,g,m,d',b.stack,b.aux,b.bij,b.pins,b.quiet,?_,b.flat,b.meaning⟩,
    t,τ,C,s,z,q.names,q.mask,q.form,q.cost.pair,?_⟩
  · rw [e];exact b.value
  · rw [e];exact q.cost.solo

end

end

end

/-! Dual motion on the recorded signed chart and an updated physical tableau coexist. The resulting representation can be used for another step whenever an exchange is empty. -/
section
open Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)

include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

local notation "Z" => ((X,key) : Job F)

open Ordinary
variable {l : Answer} {c : Addr} {x : Tableau F} {d : ℕ}
variable (g : Rooted A (fun i => a i.val) (readTree m t) J S d l (key,x,c))
  (h : Feasible A (fun i => a i.val) (readTree m t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
include g h lim
local notation "E" => readTree m (tree Z)

abbrev MoveIn (F : Type) := Job F × Tableau F × Addr × Answer
abbrev MoveOut (F : Type) := Output F × Tableau F

def move (r : MoveIn F) : MoveOut F :=
  let y := send r.1
  (y,reset r.1.1.1.1 r.2.2.1 r.2.2.2 y.1.2.1 r.2.1)

local notation "O" => (move (Z,x,c,l))

end

end NR53.Branched
