import GMP.Queries.Net.Locate

/-!
# Distinct addresses for all marked occurrences

At a layer, current representatives take even slots. Each lower
occurrence at slot i splits into two labeled copies at slots 4i+1
and 4i+3. Their values can coincide. Deleting one copy has no effect
on the membership of the other. The address expansion factor is
bounded in terms of the fixed number of layers alone.
-/

namespace GMP.Queries.Marks

open Net
open Keys.Index

variable {A B : Type} {M K J : ℕ}

abbrev Head (A : Type) := Digit.Dynamic.Row A
abbrev Pair (A : Type) := Row (A × A)

def upper (s : Multiset (Head A)) : Multiset (Row A) :=
  s.map fun x => (2*x.1,x.2.2.2)

def lower (s : Multiset (Pair A)) : Multiset (Row A) :=
  (s.map fun x => (4*x.1+1,x.2.1)) + (s.map fun x => (4*x.1+3,x.2.2))

def join (s : Multiset (Head A)) (t : Multiset (Pair A)) := upper s + lower t

def tagged : (d : ℕ) → {A : Type} → Snapshot d A → Multiset (Row A)
  | 0, _, _ => 0
  | d+1, _, u => join u.1 (tagged d u.2)

def capacity (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => 2*M+4*capacity M d

def Bounded (M : ℕ) : (d : ℕ) → {A : Type} → Snapshot d A → Prop
  | 0, _, _ => True
  | d+1, _, u => Legal M u.1 ∧ Bounded M d u.2

variable {s : Multiset (Row A)} {t : Multiset (Row B)}

theorem scalar_names (l : Legal M s) (f : ℕ → ℕ) (g : Row A → B)
    (inj : Function.Injective f) (bound : ∀ i < M, f i < K) :
    Legal K (s.map fun x => (f x.1,g x)) := by
  constructor
  · rw [Multiset.map_map]
    change (s.map (f ∘ Prod.fst)).Nodup
    rw [← Multiset.map_map]
    exact l.distinct.map inj
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    exact bound _ (l.good _ hx)

theorem plus {t : Multiset (Row A)} (x : Legal M s) (y : Legal M t)
    (e : ∀ a ∈ s, ∀ b ∈ t, a.1 ≠ b.1) : Legal M (s+t) := by
  constructor
  · rw [Multiset.map_add,Multiset.nodup_add]
    refine ⟨x.distinct,y.distinct,Multiset.disjoint_left.mpr ?_⟩
    intro i p q
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp p
    obtain ⟨b,hb,be⟩ := Multiset.mem_map.mp q
    exact e a ha b hb be.symm
  · intro a ha
    exact (Multiset.mem_add.mp ha).elim (x.good _) (y.good _)

theorem join_legal {s : Multiset (Head A)} {t : Multiset (Pair A)}
    (x : Legal M s) (y : Legal K t) : Legal (2*M+4*K) (join s t) := by
  apply plus
  · exact scalar_names (K := 2*M+4*K) x (fun n => 2*n) (fun z => z.2.2.2) (by intro i l e; simp only at e; omega) (by intro i l; omega)
  · unfold lower
    apply plus
    · exact scalar_names (K := 2*M+4*K) y (fun n => 4*n+1) (fun z => z.2.1)
        (by intro i l e; simp only at e; omega) (by intro i l; omega)
    · exact scalar_names (K := 2*M+4*K) y (fun n => 4*n+3) (fun z => z.2.2)
        (by intro i l e; simp only at e; omega) (by intro i l; omega)
    · intro a ha b hb
      obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hb
      dsimp; omega
  · intro a ha b hb
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp ha
    rcases Multiset.mem_add.mp hb with l|r
    · obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp l
      dsimp; omega
    · obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp r
      dsimp; omega

variable {d : ℕ} {u : Snapshot d A}

theorem Bounded.legal (a : Bounded M d u) : Legal (capacity M d) (tagged d u) := by
  induction d generalizing A with
  | zero => exact ⟨by simp [tagged],by simp [tagged]⟩
  | succ d ih =>
    rw [Bounded] at a
    exact join_legal a.1 (ih a.2)

theorem empty_bounded (d M : ℕ) : Bounded M (A := A) d (Net.empty d) := by
  induction d generalizing A with
  | zero => trivial
  | succ d ih =>
    rw [Bounded,Net.empty]
    exact ⟨⟨by simp,by simp⟩,ih⟩

@[simp] theorem tagged_empty (d : ℕ) : tagged (A := A) d (Net.empty d) = 0 := by
  induction d generalizing A with
  | zero => rfl
  | succ d ih => simp [tagged,Net.empty,ih,join,lower,upper]

end GMP.Queries.Marks
