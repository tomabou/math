import FastLDMI.Arms.TJ.Queue.Report

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable {W : List (Label (Idx A I) K)} {Y : Label (Idx A I) K}
    {U : Finset (Idx A I)} {φ : Idx A I → Idx A I} {n : ℕ}
    {ρ : I → K} {o : Order (Idx A I)} {omitAt : ℕ → Bool}

def above (A : Type) (v : I → V → K) : Idx A I → V → K :=
  fun x => Sum.elim (fun _ => 0) v (ofLex x)

def extra (A : Type) (z : I → Finset V) : Idx A I → Finset V :=
  fun x => Sum.elim (fun _ => ∅) z (ofLex x)

@[simp] theorem above_src : above A v (src a₀) = 0 := rfl
@[simp] theorem above_pos : above A v (Lane.pos i) = v i := rfl
@[simp] theorem extra_src : extra A z (src a₀) = ∅ := rfl
@[simp] theorem extra_pos : extra A z (Lane.pos i) = z i := rfl

theorem above_row : TF.row (above A v) r = wide A (TF.row v r) := by
  funext x
  induction x using Lane.cases with
  | u a => change r ⬝ᵥ (0 : V → K) = 0;simp
  | v i => rfl

theorem extra_gather : TF.gather (extra A z) (bundle a₀ a) = TF.gather z a := by
  rw [bundle,TF.gather_insert,extra_src,empty_union]
  ext x
  simp only [TF.gather,mem_biUnion,push,mem_image]
  constructor
  · rintro ⟨_,⟨i,t,rfl⟩,u⟩
    exact ⟨i,t,u⟩
  rintro ⟨i,m,u⟩
  exact ⟨_,⟨_,m,rfl⟩,u⟩

theorem extra_decode : TF.decode (extra A z) (bundle a₀ a) (Lane.pos i) =
    TF.decode z a i := by rw [TF.decode,extra_gather,extra_pos];rfl

theorem Program.dim (p : Program h B s l C v z L J T π H) :
    Fintype.card I = s.card := by
  obtain ⟨a⟩ := p.nonempty
  have y := p.scheme.faces _ (p.source.listed a)
  have u : allPos L = univ := eq_univ_of_forall (fun i => allPos_mem.mpr (y.all i))
  rw [← allPos_card y.aligned p.scheme.ready p.scheme.slice.march,u,card_univ]

theorem Program.support (p : Program h B s l C v z L J T π H)
    (x : Idx A I) : Supp s (above A v x) := by
  induction x using Lane.cases with
  | u a => intro;intro;rfl
  | v i =>
    obtain ⟨a⟩ := p.nonempty
    obtain ⟨X,b,c⟩ := (p.scheme.faces _ (p.source.listed a)).all i
    obtain ⟨w,y,_⟩ := p.scheme.slice.march.member (X:=X.site) (List.mem_map_of_mem b)
    have g := p.scheme.ready _ b
    rw [above_pos]
    rcases mem_insert.mp c with rfl|c
    · rw [g.base,Site.base]
      intro j k
      simp [show j ≠ X.site.pivot from fun e => k (e ▸ y w.mem)]
    exact (g.inside _ c).1.mono y

end Queue

end
end FastLDMI.Arms.TJ
