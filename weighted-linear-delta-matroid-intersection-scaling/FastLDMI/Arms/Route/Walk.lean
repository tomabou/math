import FastLDMI.Arms.Route.Marks
import FastLDMI.Arms.TF.Assemble

/-! # Forward traversal and maximality -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Route
open Polar TF

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {X Y : Site V K} {P Q L : List (Site V K)} {f r g x y : V → K}

open Dag Scalar
variable [DecidableEq K]

abbrev Action (V K : Type) := Site V K → (V → K) → List V → ℕ → Prop

structure Available (h : V → V) (B : Matrix V V K) (D : Action V K)
    (c : ℕ) (X : Site V K) : Prop where
  exists_run : ∀ r, ¬X.off r → ∃ q t, D X r q t
  correct : ∀ r, ¬X.off r → ∀ q t, D X r q t →
    q.Nodup ∧ Maximal h B X r q.toFinset ∧ t ≤ c*X.zone.card^2

def walkFee := steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.jump]

inductive Walk (B : Matrix V V K) (D : Action V K) :
    List (Site V K) → (V → K) → List V → ℕ → Prop
  | nil {r} : Walk B D [] r [] (steps [.read,.jump,.write])
  | skip {X P r s n} : (quiet X r).result = true → Walk B D P r s n →
      Walk B D (X :: P) r s ((quiet X r).time+walkFee+n)
  | take {X P r s n t m} : (quiet X r).result ≠ true → D X r t m →
      Walk B D P (B X.pivot) s n →
      Walk B D (X :: P) r (t ++ s) ((quiet X r).time+walkFee+n+m+emitCost t+
        steps [.read,.jump,.read,.jump,.write])

variable {D : Action V K} {c n : ℕ} {Z : List V}

theorem walk_exists (w : ∀ X ∈ P, Available h B D c X) (f r : V → K) :
    ∃ Z n, Walk B D (marks B f P).result r Z n := by
  induction P generalizing r with
  | nil => exact ⟨_,_,.nil⟩
  | cons X P ih =>
    rw [marks_cons]
    have g := ih (fun _ m => w _ (.tail _ m))
    split
    · by_cases k : (quiet X r).result = true
      · obtain ⟨z,n,u⟩ := g r
        exact ⟨_,_,.skip k u⟩
      obtain ⟨z,n,u⟩ := (w X (.head _)).exists_run r (fun n => k ((quiet_eq X r).1.mpr n))
      obtain ⟨s,l,y⟩ := g (B X.pivot)
      exact ⟨_,_,.take k u y⟩
    exact g r

theorem Walk.correct (w : ∀ X ∈ P, Available h B D c X) (z : Flow h B f s P t)
    (e : Walk B D (marks B f P).result r Z n) :
    Z.Nodup ∧ Answer h B s f r Z.toFinset ∧ n ≤ (c+100)*s.card^2+3 := by
  induction P generalizing r s Z n with
  | nil =>
    cases e
    exact ⟨.nil,.inl ⟨rfl,z.last⟩,by simp [steps]⟩
  | cons X P ih =>
    obtain ⟨u,a,d,k,rfl,y,l⟩ := z.step
    have v {r n Z} (e : Walk B D (marks B f P).result r Z n) :=
      ih (fun _ m => w _ (.tail _ m)) l e
    have b := card_pos.mpr (show X.zone.Nonempty from ⟨_,a.mem⟩)
    have g : (c+100)*u.card^2 + c*X.zone.card^2 + 20*X.zone.card + 20 ≤
        (c+100)*(X.zone.card+u.card)^2 := by
      have m : 20*X.zone.card + 20 ≤ 100*X.zone.card^2 := by nlinarith
      ring_nf at *
      omega
    rw [marks_cons] at e
    rw [card_union_of_disjoint y.disjoint]
    split at e
    next q =>
      have b' := (l.enabled (X := X)).mp q
      cases e with
      | skip m h =>
        obtain ⟨u,v,t⟩ := v h
        refine ⟨u,Answer.skip a d k y l.clean (fun z => z.2 ((quiet_eq X r).1.mp m)) v,?_⟩
        rw [(quiet_eq X r).2,show walkFee = 10 from rfl]
        omega
      | @take _ _ _ tail n top m o p q =>
        obtain ⟨nd,w',s⟩ := (w X (.head _)).correct _
          (fun n => o ((quiet_eq X r).1.mpr n)) _ _ p
        obtain ⟨nt,e',s'⟩ := v q
        have sep : Disjoint top.toFinset tail.toFinset :=
          y.disjoint.mono w'.1.1.sub e'.within
        have r' : top.length ≤ X.zone.card := by
          rw [← List.toFinset_card_of_nodup nd]
          exact card_le_card w'.1.1.sub
        refine ⟨List.nodup_append'.mpr ⟨nd,nt,?_⟩,?_,?_⟩
        · exact fun {_} hx hy => disjoint_left.mp sep (by simpa using hx) (by simpa using hy)
        · rw [List.toFinset_append];exact Answer.take d k y l.clean b' w' e'
        rw [(quiet_eq X r).2,show walkFee = 10 from rfl,emitCost_eq]
        simp only [steps,List.length_cons,List.length_nil]
        omega
    next q =>
      obtain ⟨nd,m,b⟩ := v e
      exact ⟨nd,Answer.skip a d k y l.clean (fun h => q (l.enabled.mpr h.1)) m,by omega⟩

end FastLDMI.Arms.Route
