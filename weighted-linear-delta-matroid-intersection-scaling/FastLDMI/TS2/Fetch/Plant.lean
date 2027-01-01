import FastLDMI.TS2.Fetch.Capture

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Fetch

open Dag
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {k c : ℕ}
    {M : Fin n → Symbol (Fin n) K} {s t a w : Finset (Fin n)}
    {x : Symbol (Fin n) K} {u : List (Mark (Fin n) K)}
    {T : List (Fin n × Fin n)} {S : List (Script (Fin n) K)}
    {C : Dag.Board (Fin n) K}

open TF
variable {V : Type} [Fintype V] [DecidableEq V] {h : V → V} {B : Matrix V V K}
    {A : Site V K} {E : Engine V K} {U : List (Entry V K)}
    {s : Finset V} {b m : ℕ}

mutual

inductive Plant (ol : AxesOrder) (B : Matrix V V K) (D : Splitter V K) :
    Site V K → Engine V K → ℕ → Prop
  | single {A E t} : A.zone.card ≤ 2 → Tiny A E t → Plant ol B D A E (inspect+t)
  | branch {A E P U m b t} : 2 < A.zone.card → D A P m →
      Germ ol B D P U b → Capture ol B A U E t → Plant ol B D A E (inspect+m+b+t)

inductive Germ (ol : AxesOrder) (B : Matrix V V K) (D : Splitter V K) :
    List (Site V K) → List (Entry V K) → ℕ → Prop
  | nil : Germ ol B D [] [] (steps [.read,.jump,.write])
  | cons {A E P U s t} : Plant ol B D A E s → Germ ol B D P U t →
      Germ ol B D (A :: P) (⟨A.pivot,E⟩ :: U)
        (steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.write,.write,.write]+s+t)

end

variable {D : Splitter V K} {b k : ℕ} {ol : AxesOrder} {Q : List (Site V K)}



def Yield (h : V → V) (B : Matrix V V K) (b k : ℕ) (A : Site V K)
    (E : Engine V K) (t : ℕ) :=
  t ≤ prep b k*A.zone.card^2 ∧ (∃ n, ∃ F : Book V K n, F.Rule h B A ∧ TF.Good E F (rate k)) ∧ Fast E ∧ Unique E

def Promise (h : V → V) (B : Matrix V V K) (D : Splitter V K) (ol : AxesOrder)
    (b k : ℕ) (A : Site V K) :=
  (∃ E t, Plant ol B D A E t) ∧ ∀ E t, Plant ol B D A E t → Yield h B b k A E t

theorem germ_exists (s : ∀ A ∈ Q, Promise h B D ol b k A) :
    ∃ U t, Germ ol B D Q U t := by
  induction Q with
  | nil => exact ⟨_,_,.nil⟩
  | cons A Q ih =>
    obtain ⟨E,t,w⟩ := (s _ (.head _)).1
    obtain ⟨U,l,v⟩ := ih (fun _ e => s _ (.tail _ e))
    exact ⟨_,_,.cons w v⟩

theorem Germ.loaded (z : Germ ol B D Q U m)
    (p : March h B s Q ∅) (v : ∀ A ∈ Q, Promise h B D ol b k A) :
    Loaded h B (rate k) U Q ∧ m ≤ prep b k*s.card^2 + 11*s.card + 3 ∧ Solid U := by
  induction Q generalizing s U m with
  | nil => cases z;rw [p.last];exact ⟨ .nil,by simp [steps],by simp [Solid]⟩
  | cons A P ih =>
    cases z with
    | cons e y =>
      obtain ⟨q,a,rfl,c',z⟩ := p.step
      obtain ⟨u,m,q⟩ := ih y z (fun _ j => v _ (.tail _ j))
      obtain ⟨w,⟨n,F,r,g⟩,f⟩ := (v _ (.head _)).2 _ _ e
      have y := card_pos.mpr (show A.zone.Nonempty from ⟨_,a.mem⟩)
      refine ⟨.cons ⟨rfl,n,F,r,g⟩ u,?_,?_⟩
      case refine_2 =>
        intro z h
        rcases List.mem_cons.mp h with rfl|a
        · exact f
        exact q _ a
      rw [card_union_of_disjoint c'.disjoint]
      simp only [steps,List.length_cons,List.length_nil]
      ring_nf at *
      omega

end Fetch

end
end FastLDMI.TS2
