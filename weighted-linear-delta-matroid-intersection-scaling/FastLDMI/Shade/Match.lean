import FastLDMI.Shade.Marked

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

variable [DecidableEq K]

theorem witness (r : History n B P Q D C h q L τ z M) (k : i ∈ C) (b : ¬quiet D C) :
    Witness D C i (tree h q τ) z.out := by
  induction r with
  | idle a =>
    obtain ⟨j,g,t⟩ := not_disjoint_iff.mp b
    exact (a j t g).elim
  | leaf =>
    obtain ⟨j,g,t⟩ := not_disjoint_iff.mp b
    exact ⟨j,t,g,Stay.constant rfl (by rw [add_zero];exact le_rfl)⟩
  | fork _ old v f walk _ ih =>
    exact rise old k b (low_witness v f ih k b) walk

theorem no_visit (s : i ∈ D) (k : i ∈ C) (h : V) (τ : Twig V K) :
    visit D i C h τ = [] := by
  induction τ generalizing C h with
  | point | pair => rfl
  | fork _ _ b a ih =>
    rw [visit,put_hot (marked k s)]
    exact ih _ (mem_part.mpr ⟨k,rfl⟩) _

theorem no_travel (s : i ∈ D) (k : i ∈ C) (x : Store V K) :
    travel D C i x = [] :=
  no_visit s (mem_part.mpr ⟨k,rfl⟩) _ _

theorem matched {c : ℕ} (w : Given n c P Q C D h x L)
    (r : Correct n (c*D.card) P Q C D h x.q L (x.nodes h) z) (k : i ∈ C) :
    Close ((3*(c*D.card):ℕ):ℤ) (travel D C i x) (travel D C i z.out) := by
  by_cases e : i ∈ D
  · rw [no_travel e k,no_travel e k]; exact Close.self _ (Int.natCast_nonneg _)
  obtain ⟨M,s,a⟩ := r
  obtain ⟨u,y⟩ := w.nonempty
  obtain ⟨j,g,t,b⟩ := witness a k (marked (w.subset y) y)
  have p : i ≠ j := fun r => e (r.symm ▸ t)
  have q : P.mate i ≠ j := fun r => e ((w.closed i k).mp (r.symm ▸ t))
  have m := Armed.dist_ceiling w.scope s k g
  rw [Armed.dist,if_neg (not_or.mpr ⟨p,q⟩)] at m
  have d : part C x.m h = C := by
    ext i; exact mem_part.trans ⟨And.left,fun u => ⟨u,w.one i u⟩⟩
  rw [Stay,travel_tree] at b
  rw [travel,w.one i k,d]
  exact b.bigger (by omega)


end
end FastLDMI.Shade
