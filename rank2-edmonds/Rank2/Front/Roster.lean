import Rank2.ExpandPass.Decide

/-! A group is either retained or consumed once. The retained areas
remain disjoint. For a short retained area the tests are permanent
under the monotone removal of used crossing equations. -/


set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 

variable {t t' : Trail m} {G G' : Area m}


structure Roster (m : ℕ) where
  tasks : Jobs m
  held : Area m
  saved : Fin m → Trail m

def Roster.area (u : Roster m) (i : Fin m) := (u.saved i).area
def Roster.empty (m : ℕ) : Roster m := ⟨Jobs.nil m,∅,fun _ => ⟨∅,fun _ => ⟨∅,0,0⟩⟩⟩
def Roster.keep (u : Roster m) (i : Fin m) (t : Trail m) :=
  Roster.mk u.tasks (insert i u.held) (Function.update u.saved i t)
def Roster.pay (u : Roster m) (f : Jobs m) :=
  Roster.mk (u.tasks.add f) (u.held \ f.used) u.saved

structure Sound (k : ℕ) (B : Mid m K) (D : Forest.EntryTable m 2 K)
    (l : Log m K) (G : Area m) (u : Roster m) : Prop where
  tasks : u.tasks.Valid k B D l
  parts : u.held ∪ u.tasks.used = G
  apart : Disjoint u.held u.tasks.used
  disjoint : (u.held : Set (Fin m)).PairwiseDisjoint u.area
  seen : ∀ i ∈ u.held, Trace B l.flat k i (u.saved i)
  clear : ∀ i ∈ u.held, (u.area i).card < k^2 → Clear B D l u.tasks.skip i (u.area i)

variable {u₁ u₂ : Roster m}

theorem empty_ok (k : ℕ) (B : Mid m K) (D : Forest.EntryTable m 2 K) (l : Log m K) :
    Sound k B D l ∅ (Roster.empty m) := by
  refine ⟨Jobs.nil_ok ..,by simp [Roster.empty,Jobs.nil],disjoint_empty_left _,?_,?_,?_⟩
  · intro i hi;exact (notMem_empty i hi).elim
  · intro i hi;exact (notMem_empty i hi).elim
  intro i hi;exact (notMem_empty i hi).elim

theorem Sound.sub (hs : Sound k B D₂ l G u₁) : u₁.held ⊆ G :=
  hs.parts ▸ subset_union_left

theorem Sound.used (hs : Sound k B D₂ l G u₁) : u₁.tasks.used ⊆ G :=
  hs.parts ▸ subset_union_right

theorem Sound.keep (hs : Sound k B D₂ l G u₁) (hi : i ∉ G)
    (ht : Trace B l.flat k i t)
    (hp : ∀ j ∈ u₁.held, Disjoint t.area (u₁.area j))
    (ha : t.area.card < k^2 → Clear B D₂ l u₁.tasks.skip i t.area) :
    Sound k B D₂ l (insert i G) (u₁.keep i t) := by
  refine ⟨hs.tasks,by simp only [Roster.keep,insert_union,hs.parts],?_,?_,?_,?_⟩
  · exact disjoint_insert_left.mpr ⟨fun h => hi (hs.used h),hs.apart⟩
  · intro j hj r hr hne
    have hj' : j ∈ insert i u₁.held := hj
    have hr' : r ∈ insert i u₁.held := hr
    by_cases h : j = i
    · subst j
      simpa [Function.onFun,Roster.keep,Roster.area,Ne.symm hne] using
        hp r ((mem_insert.mp hr').resolve_left (Ne.symm hne))
    have hj'' := (mem_insert.mp hj').resolve_left h
    by_cases h' : r = i
    · subst r
      simpa [Function.onFun,Roster.keep,Roster.area,h] using (hp j hj'').symm
    simpa [Function.onFun,Roster.keep,Roster.area,h,h'] using
      hs.disjoint hj'' ((mem_insert.mp hr').resolve_left h') hne
  · intro j hj
    by_cases h : j = i
    · subst j;simpa [Roster.keep] using ht
    simpa [Roster.keep,h] using hs.seen j ((mem_insert.mp hj).resolve_left h)
  intro j hj
  by_cases h : j = i
  · subst j;simpa [Function.onFun,Roster.keep,Roster.area] using ha
  simpa [Function.onFun,Roster.keep,Roster.area,h] using hs.clear j ((mem_insert.mp hj).resolve_left h)

end Round
end Rank2.Local

