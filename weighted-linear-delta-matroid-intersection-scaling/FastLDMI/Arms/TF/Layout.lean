import FastLDMI.Arms.TF.Positions

/-! # Packing the child circuits and their semantic blocks -/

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


inductive Pack (h : V → V) (B : Matrix V V K) (c : ℕ)
    (v : Fin n → V → K) (d : Fin n → Finset V) :
    ℕ → List (Entry V K) → List (Band (Fin n) V K) → Prop
  | nil : Pack h B c v d n [] []
  | cons {l U P X api m} {F : Book V K m} {pos : Fin m → Fin n} :
      F.Rule h B X.site → Good api F c → Positions l X pos → Place F v d X pos →
      Pack h B c v d (l+(m+1)) U P →
      Pack h B c v d l (⟨X.site.pivot,api⟩ :: U) (X :: P)

namespace Pack

theorem end_eq (z : Pack h B c v d l U P) : l + width U = n := by
  induction z with
  | nil => simp [width]
  | cons _ g _ _ _ ih => rw [width,g.size,← Nat.add_assoc];exact ih

theorem used (z : Pack h B c v d l U P) (i : Fin n) :
    l ≤ i.val ↔ ∃ X ∈ P, i ∈ X.full := by
  induction z with
  | nil => simp
  | cons _ _ y _ _ ih =>
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,← ih,y.full]
    omega

theorem aligned (z : Pack h B c v d l U P) : Aligned P := by
  induction z with
  | nil => exact .nil
  | cons _ _ y _ t ih =>
    refine List.pairwise_cons.mpr ⟨fun Y m i b j u => ?_,ih⟩
    exact ((y.full _).mp b).2.trans_le ((t.used _).mpr ⟨_,m,u⟩)

theorem ready (z : Pack h B c v d l U P) : Ready h B v d P := by
  induction z with
  | nil => simp [Ready]
  | cons p _ _ a _ ih =>
    intro Y k
    rcases List.mem_cons.mp k with rfl|w
    · exact a.inlet p
    exact ih _ w

theorem change (z : Pack h B c v d l U P)
    {v' : Fin n → V → K} {d' : Fin n → Finset V}
    (w : ∀ i : Fin n, l ≤ i.val → v' i = v i ∧ d' i = d i) :
    Pack h B c v' d' l U P := by
  induction z with
  | nil => exact .nil
  | @cons l U P X api m F pos p g y b t ih =>
    have q (i) (k : i ∈ X.full) := w i ((y.full _).mp k).1
    have a (i) : pos i ∈ X.full := Band.mem ((y.hit _).mpr ⟨i,rfl⟩)
    refine .cons p g y ⟨b.order,b.exact,b.sep,(q _ X.head).1.trans b.base,
      fun i => (q _ (a i)).1.trans (b.vec i),fun i => (q _ (a i)).2.trans (b.sel i)⟩
      (ih (fun i k => w _ (by omega)))

theorem exists_pack {Q : List (Site V K)} (z : Loaded h B c U Q)
    (k : l+width U = n) :
    ∃ P v d, sites P = Q ∧ Pack h B c (n := n) v d l U P := by
  induction z generalizing l with
  | nil =>
    rw [width,Nat.add_zero] at k
    subst l
    exact ⟨[],0,fun _ => ∅,rfl,.nil⟩
  | @cons e A U Q y _ ih =>
    obtain ⟨pivot,api⟩ := e
    obtain ⟨eq,m,F,p,g⟩ := y
    change pivot = _ at eq
    subst pivot
    rw [width,g.size,← Nat.add_assoc] at k
    obtain ⟨P,v,d,rfl,w⟩ := ih k
    obtain ⟨X,pos,rfl,u⟩ := Positions.exists_pos (l := l) (m := m) (n := n) (by omega) A
    obtain ⟨v',d',b,r⟩ := install u F v d
    exact ⟨_,_,_,rfl,.cons p g u b (w.change r)⟩

end Pack
end FastLDMI.Arms.TF

/-! # Building the owner and pivot tables

An owner is the address of the cap. A separate scan for each address
already suffices for the quadratic time bound.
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


open Scalar

def slot (root : V) (i : ℕ) : ℕ → List (Entry V K) → Measured (Cell V)
  | _,[] => ⟨⟨0,root⟩,steps [.read,.jump,.read,.write,.write]⟩
  | l,u :: U =>
    let stop := l+(u.api.width+1)
    let head := steps [.read,.jump,.read,.read,.read,.read,.add,.add,.read,.jump]
    if i < stop then
      ⟨⟨l,u.pivot⟩,head+steps [.read,.read,.write,.write]⟩
    else
      let b := slot root i stop U
      ⟨b.result,head+steps [.read,.jump]+b.time⟩

def cells (n : ℕ) (root : V) (U : List (Entry V K)) (i : Fin n) :=
  (slot root i.val 0 U).result

omit [Fintype V] [DecidableEq V] [Field K] in
theorem slot_time (root : V) (i l : ℕ) (U : List (Entry V K)) :
    (slot root i l U).time ≤ 20*(width U+1) := by
  induction U generalizing l with
  | nil => simp [slot,steps,width]
  | cons x U ih =>
    have u := ih (l+(x.api.width+1))
    rw [slot,width]
    split <;> simp only [steps,List.length_cons,List.length_nil] at * <;> omega

theorem Pack.slot (z : Pack h B c v d l U P) (root : V)
    (a : X ∈ P) (b : i ∈ X.full) :
    (TF.slot root i.val l U).result = ⟨X.cap.val,X.site.pivot⟩ := by
  induction z with
  | nil => simp at a
  | cons p g y _ t ih =>
    rw [TF.slot,g.size]
    rcases List.mem_cons.mp a with h|h
    · subst X
      rw [if_pos ((y.full _).mp b).2,y.cap]
    rw [if_neg ((t.used _).mpr ⟨X,h,b⟩).not_gt]
    exact ih h

structure Table (P : List (Band (Fin n) V K)) (M : Fin n → Cell V) : Prop where
  atCell : ∀ X ∈ P, ∀ i ∈ X.full, M i = ⟨X.cap.val,X.site.pivot⟩
  first : ∀ X ∈ P, ∀ i ∈ X.via, X.cap < i

theorem Pack.first (z : Pack h B c v d l U P) (a : X ∈ P) (b : i ∈ X.via) :
    X.cap < i := by
  induction z with
  | nil => simp at a
  | cons _ _ y _ _ ih =>
    rcases List.mem_cons.mp a with h|h
    · subst X;rw [Fin.lt_def,y.cap];exact ((y.via _).mp b).1
    exact ih h

theorem Pack.table (z : Pack h B c v d 0 U P) (root : V) :
    Table P (cells n root U) :=
  ⟨fun _ a _ b => z.slot root a b,fun _ a _ b => z.first a b⟩

end FastLDMI.Arms.TF

/-! # Order the terminal pairs by decreasing transit position -/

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

variable {M : Fin n → Cell V}

def labelOf (M : Fin n → Cell V) (i : Fin n) : Option (Fin n × Fin n) :=
  if e : (M i).base < i.val then some (⟨(M i).base,e.trans i.isLt⟩,i) else none

def tags (M : Fin n → Cell V) := (List.finRange n).reverse.filterMap (labelOf M)

omit [Fintype V] [Field K] [DecidableEq V] in
theorem Table.label (z : Table P M)
    (all : ∀ i, ∃ X ∈ P, i ∈ X.full) (t : Fin n × Fin n) :
    t ∈ tags M ↔ ∃ X ∈ P, t.1 = X.cap ∧ t.2 ∈ X.via := by
  rcases t with ⟨j,i⟩
  rw [tags,List.mem_filterMap]
  constructor
  · rintro ⟨a,_,y⟩
    obtain ⟨X,b,m⟩ := all a
    rw [labelOf] at y
    split at y
    next h =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj y)
      have eq := congrArg Cell.base (z.atCell X b _ m)
      change (M a).base = X.cap.val at eq
      exact ⟨X,b,Fin.ext eq,(mem_insert.mp m).resolve_left (by rw [Fin.ext_iff];omega)⟩
    contradiction
  rintro ⟨X,b,rfl,y⟩
  have u := congrArg Cell.base (z.atCell X b _ (Band.mem y))
  have v := z.first X b i y
  change (M i).base = X.cap.val at u
  exact ⟨i,by simp,by rw [labelOf,dif_pos (show (M i).base < i.val from u ▸ v)];simp; exact Fin.ext u⟩

omit [Fintype V] [Field K] [DecidableEq V] in
theorem Table.schedule (z : Table P M)
    (all : ∀ i, ∃ X ∈ P, i ∈ X.full) : Schedule P (tags M) := by
  refine ⟨z.label all,?_,?_⟩
  · have h : (List.finRange n).reverse.Pairwise (fun x y => y < x) := by
      rw [List.pairwise_reverse]
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa [Fin.lt_def] using hij
    refine h.filterMap (labelOf M) ?_
    intro i j y a e b m
    simp only [labelOf] at e m
    split at e <;> split at m <;> try contradiction
    rw [← Option.some.inj e,← Option.some.inj m]
    exact y
  rw [Fintype.card_fin]
  exact (List.length_filterMap_le _ _).trans (by simp)

end FastLDMI.Arms.TF

/-! # Fill the numerical DAG by scalar masks on dense evaluated rows -/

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

variable {M : Fin n → Cell V}

def masked (M : Fin n → Cell V) (base : Fin n → K)
    (D : Fin n → Fin n → K) : Board (Fin n) K :=
  (base,fun i j => if (M j).base < j.val ∧ j.val < (M i).base then D j i else 0)

omit [Fintype V] [DecidableEq V] [Field K] in
theorem Table.early (t : Table (P ++ X :: L) M)
    (u : Aligned (P ++ X :: L)) (b : i ∈ X.full) (k : Y ∈ P) (m : j ∈ Y.via) :
    (M j).base < j.val ∧ j.val < (M i).base := by
  have y := List.mem_append_left (X :: L) k
  have x : X ∈ P ++ X :: L := by simp
  rw [t.atCell X x i b,t.atCell Y y j (Band.mem m)]
  exact ⟨t.first Y y j m,u.split.2.2 Y k X (.head _) _ (Band.mem m) _ X.head⟩

omit [Fintype V] [DecidableEq V] [Field K] in
theorem Table.previous (t : Table (P ++ X :: L) M) (u : Aligned (P ++ X :: L))
    (all : ∀ i, ∃ Y ∈ P ++ X :: L, i ∈ Y.full) (b : i ∈ X.full)
    (a : (M j).base < j.val ∧ j.val < (M i).base) : ∃ Y ∈ P, j ∈ Y.via := by
  obtain ⟨Y,m,y⟩ := all j
  have x : X ∈ P ++ X :: L := by simp
  rw [t.atCell X x i b,t.atCell Y m j y] at a
  change Y.cap < j ∧ j < X.cap at a
  have h := (mem_insert.mp y).resolve_left a.1.ne'
  rcases List.mem_append.mp m with z|z
  · exact ⟨Y,z,h⟩
  rcases List.mem_cons.mp z with rfl|z
  · exact (a.2.asymm a.1).elim
  exact (a.2.asymm (u.split.2.1.cons.1 _ z _ X.head _ y)).elim

omit [DecidableEq V] in
theorem Table.grid (t : Table R M) (u : Aligned R) (all : ∀ i, ∃ X ∈ R, i ∈ X.full)
    (B : Matrix V V K) (A : Site V K) (v : Fin n → V → K) :
    Grid B A.normal v R (masked M (row v A.normal) (fun j => row v (B (M j).pivot))) := by
  refine ⟨⟨fun _ _ _ _ _ _ => rfl,?_,?_⟩,u,all⟩
  · rintro P X L rfl i b Y c j m
    change (if _ then _ else _) = _
    rw [if_pos (t.early u b c m),t.atCell Y (List.mem_append_left _ c) _ (Band.mem m)]
    rfl
  rintro P X L rfl i b j w
  apply t.previous u all b
  exact by_contra fun z => w (if_neg z)

end FastLDMI.Arms.TF
