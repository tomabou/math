import FastLDMI.Arms.TF.Join
import FastLDMI.Arms.TF.Leaf

/-! # Assembly, compilation and installation of a parent circuit

The axis constructor is fixed uniformly for all finite lengths. The
generation of its index array is charged as a linear loop.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}

variable [DecidableEq K]
open Scalar

abbrev AxesOrder := ∀ n, Order (Fin n)
def standardOrder : AxesOrder := fun n => ⟨.fin n ⟨1,0,0,0⟩,Fin.val,fun _ _ h => h⟩

def startCost (U : List (Entry V K)) : ℕ :=
  emitCost U + steps [.read,.jump,.read,.jump,.write,.read,.read,.write,.write,.write] +
    (width U+1)*steps [.read,.jump,.read,.add,.read,.write,.write,.jump]

inductive Stitch (ol : AxesOrder) (B : Matrix V V K) (A : Site V K) (U : List (Entry V K)) :
    Engine V K → ℕ → Prop
  | compile {J b} :
      Compile (ol (width U)) (setup (width U) B A U).result.1 (setup (width U) B A U).result.2 J b →
      Stitch ol B A U (joined U (ol (width U)) (setup (width U) B A U).result.1 J)
        (startCost U+(setup (width U) B A U).time+b)

omit [Fintype V] [DecidableEq V] [Field K] [DecidableEq K] in
theorem startCost_bound (U : List (Entry V K)) : startCost U ≤ 40*(width U+1) := by
  have q : U.length ≤ width U := by
    induction U with
    | nil => exact le_rfl
    | cons _ _ ih => rw [width,List.length_cons];omega
  simp only [startCost,emitCost_eq,steps,List.length_cons,List.length_nil]
  omega

theorem stitch_exists {Q : List (Site V K)} (ol : AxesOrder)
    (u : Loaded h B c U Q) (p : Slice h B A.zone Q)
    (a : A.Active h B) (k : 2 < A.zone.card) :
    ∃ E m, Stitch ol B A U E m := by
  obtain ⟨P,v,d,rfl,y⟩ := Pack.exists_pack u (n := width U) (l := 0) (Nat.zero_add _)
  obtain ⟨J,b,z⟩ := (y.setup_plan k a p).compile (ol _)
  exact ⟨_,_,.compile z⟩

theorem Stitch.sound {Q : List (Site V K)} {ol : AxesOrder}
    (axis : Axis V) (u : Loaded h B c U Q) (p : Slice h B A.zone Q)
    (a : A.Active h B) (k : 2 < A.zone.card) (w : Stitch ol B A U E m) :
    m ≤ (4*c+60000000)*A.zone.card^2 ∧
      ∃ n, ∃ F : Book V K n, F.Rule h B A ∧ Good E F (c+150000000) := by
  have r := u.width_eq p.march
  obtain ⟨P,v,d,rfl,y⟩ := Pack.exists_pack u (n := width U) (l := 0) (Nat.zero_add _)
  cases w with
  | @compile J b z =>
    obtain ⟨t,F,e⟩ := (y.setup_plan k a p).built axis z
    refine ⟨?_,_,F,e.rule,y.joined e _⟩
    have h := startCost_bound U
    have q := y.setup_time A
    rw [r] at h
    have q' := q.trans (show (c+150)*(width U+1)^2 ≤ (c+150)*(A.zone.card+1)^2 by rw [r])
    have g : (A.zone.card+1)^2 ≤ 4*A.zone.card^2 := by nlinarith
    have t₁ := q'.trans (Nat.mul_le_mul_left _ g)
    have t₂ := t.trans (Nat.mul_le_mul_left _ g)
    have h' := h.trans (show 40*(A.zone.card+1) ≤ 80*A.zone.card^2 by nlinarith)
    ring_nf at *
    omega

end FastLDMI.Arms.TF

/-! # Recursive preparation above a costed component splitter -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}

variable [DecidableEq K]
open Scalar

abbrev Splitter (V K : Type) := Site V K → List (Site V K) → ℕ → Prop

structure Splits (h : V → V) (B : Matrix V V K) (D : Splitter V K) (budget : ℕ) : Prop where
  exists_run : ∀ A, Clean h B A.zone → A.Active h B → 2 < A.zone.card → ∃ P t, D A P t
  correct : ∀ A, Clean h B A.zone → A.Active h B → 2 < A.zone.card → ∀ P t,
    D A P t → Slice h B A.zone P ∧ t ≤ budget*A.zone.card^2

def inspect := steps [.read,.read,.jump,.read,.jump,.read,.write]

mutual

inductive Build (ol : AxesOrder) (B : Matrix V V K) (D : Splitter V K) :
    Site V K → Engine V K → ℕ → Prop
  | single {A E t} : A.zone.card ≤ 2 → Tiny A E t → Build ol B D A E (inspect+t)
  | branch {A E P U m b t} : 2 < A.zone.card → D A P m →
      Grow ol B D P U b → Stitch ol B A U E t → Build ol B D A E (inspect+m+b+t)

inductive Grow (ol : AxesOrder) (B : Matrix V V K) (D : Splitter V K) :
    List (Site V K) → List (Entry V K) → ℕ → Prop
  | nil : Grow ol B D [] [] (steps [.read,.jump,.write])
  | cons {A E P U s t} : Build ol B D A E s → Grow ol B D P U t →
      Grow ol B D (A :: P) (⟨A.pivot,E⟩ :: U)
        (steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.write,.write,.write]+s+t)

end

variable {D : Splitter V K} {b k : ℕ} {ol : AxesOrder} {Q : List (Site V K)}

def rate (k : ℕ) := 150000000*(k+1)
def prep (b k : ℕ) := (b+1000000000)*(k+1)^2

def Result (h : V → V) (B : Matrix V V K) (b k : ℕ) (A : Site V K)
    (E : Engine V K) (t : ℕ) :=
  t ≤ prep b k*A.zone.card^2 ∧ ∃ n, ∃ F : Book V K n, F.Rule h B A ∧ Good E F (rate k)

def Solves (h : V → V) (B : Matrix V V K) (D : Splitter V K) (ol : AxesOrder)
    (b k : ℕ) (A : Site V K) :=
  (∃ E t, Build ol B D A E t) ∧ ∀ E t, Build ol B D A E t → Result h B b k A E t

theorem grow_exists (s : ∀ A ∈ Q, Solves h B D ol b k A) :
    ∃ U t, Grow ol B D Q U t := by
  induction Q with
  | nil => exact ⟨_,_,.nil⟩
  | cons A Q ih =>
    obtain ⟨E,t,w⟩ := (s _ (.head _)).1
    obtain ⟨U,l,v⟩ := ih (fun _ e => s _ (.tail _ e))
    exact ⟨_,_,.cons w v⟩

theorem Grow.loaded (z : Grow ol B D Q U m)
    (p : March h B s Q ∅) (v : ∀ A ∈ Q, Solves h B D ol b k A) :
    Loaded h B (rate k) U Q ∧ m ≤ prep b k*s.card^2 + 11*s.card + 3 := by
  induction Q generalizing s U m with
  | nil => cases z;rw [p.last];exact ⟨.nil,by simp [steps]⟩
  | cons A P ih =>
    cases z with
    | cons e y =>
      obtain ⟨q,a,rfl,c',z⟩ := p.step
      obtain ⟨u,m⟩ := ih y z (fun _ j => v _ (.tail _ j))
      obtain ⟨w,n,F,r,g⟩ := (v _ (.head _)).2 _ _ e
      have y := card_pos.mpr (show A.zone.Nonempty from ⟨_,a.mem⟩)
      refine ⟨.cons ⟨rfl,n,F,r,g⟩ u,?_⟩
      rw [card_union_of_disjoint c'.disjoint]
      simp only [steps,List.length_cons,List.length_nil]
      ring_nf at *
      omega
  
end FastLDMI.Arms.TF

/-! # Halving controls total preparation and query costs -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}

variable [DecidableEq K]
variable {D : Splitter V K} {b k : ℕ} {ol : AxesOrder} {Q : List (Site V K)}

theorem tiny_solves (p : Clean h B A.zone) (a : A.Active h B)
    (m : A.zone.card ≤ 2) : Solves h B D ol b k A := by
  obtain ⟨E,t,w⟩ := tiny_exists a p m
  refine ⟨⟨_,_,.single m w⟩,fun E t q => ?_⟩
  cases q with
  | branch y => exact (y.not_ge m).elim
  | single _ x =>
    obtain ⟨l,u,F,r,z⟩ := x.output a p
    refine ⟨?_,1,F,r,z.mono (by unfold rate;omega)⟩
    rw [l,show inspect = 7 from rfl]
    unfold prep
    ring_nf;omega

theorem node_bound {x y z : ℕ} (n' : 2 < n) (q : x ≤ b*n^2)
    (r : y ≤ prep b k*n^2 + 11*n + 3) (p : z ≤ (4*rate k+60000000)*n^2) :
    inspect+x+y+z ≤ prep b (k+1)*n^2 := by
  have a : 11*n + 10 ≤ 20*n^2 := by nlinarith
  unfold prep at r ⊢
  unfold rate at p
  unfold inspect
  simp only [steps,List.length_cons,List.length_nil]
  ring_nf at *
  omega

theorem large_solves (axis : Axis V) (p : Clean h B A.zone) (a : A.Active h B)
    (m : 2 < A.zone.card) (v : Splits h B D b)
    (ih : ∀ Q, Slice h B A.zone Q → ∀ X ∈ Q, Solves h B D ol b k X) :
    Solves h B D ol b (k+1) A := by
  constructor
  · obtain ⟨Q,t,z⟩ := v.exists_run _ p a m
    have e := (v.correct _ p a m _ _ z).1
    obtain ⟨U,n,r⟩ := grow_exists (ih _ e)
    obtain ⟨E,l,f⟩ := stitch_exists ol (r.loaded e.march (ih _ e)).1 e a m
    exact ⟨_,_,.branch m z r f⟩
  intro E y w
  cases w with
  | single h => exact (m.not_ge h).elim
  | branch _ x g u =>
    obtain ⟨r,e⟩ := v.correct _ p a m _ _ x
    obtain ⟨i,d⟩ := g.loaded r.march (ih _ r)
    obtain ⟨z,n,F,q,b⟩ := u.sound axis i r a m
    exact ⟨node_bound m e d z,n,F,q,b.mono (by unfold rate;omega)⟩

theorem solve (axis : Axis V) (p : Clean h B A.zone) (a : A.Active h B)
    (m : A.zone.card ≤ 2^k) (v : Splits h B D b) : Solves h B D ol b k A := by
  induction k generalizing A with
  | zero =>
    rw [pow_zero] at m
    exact tiny_solves p a (by omega)
  | succ k ih =>
    by_cases y : A.zone.card ≤ 2
    · exact tiny_solves p a y
    have t := lt_of_not_ge y
    refine large_solves axis p a t v (fun Q e X h => ?_)
    have q := e.small t h
    rw [pow_succ] at m
    exact ih (e.march.clean_site p h) (e.march.member h).1 (by omega)

end FastLDMI.Arms.TF
