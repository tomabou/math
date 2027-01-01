import FastLDMI.Audit.Sites.Display
import FastLDMI.Audit.Sites.Edges
import FastLDMI.Gale.Run

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Gale
variable [DecidableEq K] {Q : BoardOut V K} {P : List (Site V K)}
    {L : List (Label V K)} {l r xs : List V}

def BoardOut.chart (Q : BoardOut V K) : Chart V K Q.count :=
  ⟨Q.labels,univ,Q.rest⟩

inductive ArrangeRows (B : Matrix V V K) (Q : BoardOut V K) :
    List (Label V K) → ℕ → Prop
  | run {G a L k} : G = links B Q.chart → a = initial G.result univ →
      Pushes Q.labels G.result univ a.result L k →
      ArrangeRows B Q L (G.time+a.time+k+
        steps [.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.jump,.write])

theorem arrange_pad (v : Q.Valid d) (z : Gale.Arrange B Q.sheet.F P m) :
    ∃ L, ArrangeRows B Q L m ∧ project L = P ∧ Named d L := by
  cases z with
  | run q =>
    obtain ⟨L,e,rfl⟩ := queue_pad (M:=Q.labels) q
    exact ⟨_,.run (links_exact B (C:=Q.chart) (d:=d) v).symm rfl e,rfl,
      (queue_drop v.1 e).2⟩

theorem arrange_drop (v : Q.Valid d) (z : ArrangeRows B Q L m) :
    Gale.Arrange B Q.sheet.F (project L) m ∧ Named d L := by
  cases z with
  | @run G a L k w b e =>
    rw [links_exact B (C:=Q.chart) (d:=d) v] at w
    subst G a
    obtain ⟨p,y⟩ := queue_drop v.1 e
    exact ⟨.run p,y⟩

variable [Fintype V]

inductive GaleRows (d : Axis V) (l r : List V) (h : V → V) (B : Matrix V V K)
    (s : Finset V) (f : V → K) : List (Label V K) → List V → ℕ → Prop
  | run {w P k} : w = displayRows d l r s ⟨h,B,f⟩ →
      ArrangeRows B w.result P k →
      GaleRows d l r h B s f P w.result.rest
        (w.time+k+steps [.read,.read,.read,.read,.read,.read,.write,.write,.write,.jump,
          .read,.read,.read,.jump,.read,.write,.write])

theorem gale_pad (z : Gale.Run d l r h B s f P u m) :
    ∃ L, GaleRows d l r h B s f L (order d u) m ∧ project L = P ∧ Named d L := by
  obtain ⟨v,e⟩ := display_exact d l r s ⟨h,B,f⟩
  cases z with
  | run a =>
    rw [e] at a ⊢
    obtain ⟨L,q,rfl,t⟩ := arrange_pad v a
    simp only [BoardOut.sheet]
    rw [← v.2]
    exact ⟨_,.run rfl q,rfl,t⟩

theorem gale_drop (z : GaleRows d l r h B s f L xs m) :
    Gale.Run d l r h B s f (project L) xs.toFinset m ∧ Named d L ∧ Ready d xs := by
  obtain ⟨v,e⟩ := display_exact d l r s ⟨h,B,f⟩
  cases z with
  | @run w P k t a =>
    subst w
    obtain ⟨q,b⟩ := arrange_drop v a
    have y := @Gale.Run.run V K _ _ _ _ d l r h B s f (project L) k
    rw [e] at y
    exact ⟨y q,b,v.2⟩

end FastLDMI.Audit.Sites
