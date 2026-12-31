import Rank2.Large.Project

/-! All input-dependent choices in the outer assembly use the same
family of static kernels. Programs are uniform in the field and do not
depend on matrix entries. -/
set_option autoImplicit false
set_option exponentiation.threshold 2000
noncomputable section
namespace Rank2.Large.Assemble
open Flow Finset
variable {I E K : Type} [Field K] [DecidableEq K] [DecidableEq I] [Fintype I] [Online.Address I]
  [DecidableEq E] [Fintype E] [Online.Address E] [Online.Numbered E] {q C b n : ℕ} {A : Matrix I E K} {g : Gauge K}

def colours (q : ℕ) := 3*q^2+2

structure Catalog (I E : Type) where
  sample : ∀ n : ℕ, Paint.Solver I E n
  reduce : ∀ F : Finset E, Projector I F

structure Valid (q C : ℕ) (p : Catalog I E) : Prop where
  dims : Paint.Dimensions q I E
  paint : ∀ n ≤ 4*q^2, Paint.Sound q (p.sample n)
  project : ∀ F, (p.reduce F).Valid (q^403) (q^909) (q^404) (C*(4*q^403))

theorem catalog (hd : Paint.Dimensions q I E) (ht : Thin q) (hs : Square q)
    (he : Eliminate q C) : ∃ p : Catalog I E, Valid q C p := by
  have hp (n : ℕ) : ∃ p : Paint.Solver I E n, n ≤ 4*q^2 → Paint.Sound q p := by
    by_cases hn : n ≤ 4*q^2
    · obtain ⟨p,hp⟩ := Paint.solver hd ht hn
      exact ⟨p,fun _ => hp⟩
    · exact ⟨fun _ => .ret (fun _ => ∅,∅),fun h => (hn h).elim⟩
  have hr (F : Finset E) :
      ∃ p : Projector I F, p.Valid (q^403) (q^909) (q^404) (C*(4*q^403)) := by
    have hi := hd.rows_le
    have hj := hd.labels_le
    have hf : Fintype.card F ≤ q^403 :=
      (Fintype.card_coe F).le.trans ((Finset.card_le_univ F).trans hj)
    obtain ⟨p,hp⟩ := he 403 907 (by decide) (by decide) I F hi hf
    obtain ⟨m₁,h₁⟩ := hs 403 907 (by decide) (by decide) F E I hf hj hi
    obtain ⟨m₂,h₂⟩ := hs 403 907 (by decide) (by decide) I E F hi hj hf
    exact ⟨⟨p,m₁,m₂⟩,hp,h₁,h₂⟩
  choose p hp using hp
  choose r hr using hr
  exact ⟨⟨p,r⟩,hd,hp,hr⟩

variable {p : Catalog I E}

def middlePeak (q C b : ℕ) :=
  Projector.peak (q^403) (q^404) (C*(4*q^403)) b

def twoPeak (q C b : ℕ) := middlePeak q C b + Paint.peak q (middlePeak q C b)

def inQuotient (p : Catalog I E) (F S : Finset E) (n : ℕ) :=
  (p.sample n S).runOn (p.reduce F).code

theorem project_cost (hq : 2000 ≤ q) :
    Projector.cost (q^403) (q^909) ≤ q^910 := by
  have hq' : 1 ≤ q := by omega
  have hn := Mono.power q 403
  have ht := Mono.power q 909
  have he : Mono q (Projector.cost (q^403) (q^909)) 42 909 :=
    ((hn.mul hn).scale 39).sum (ht.scale 3) hq'
  exact he.shift (by omega)

omit [Online.Address I] [Online.Numbered E] [Online.Address E] in
theorem inQuotient_spec (hp : Valid q C p) (ha : Small g b A)
    (F S : Finset E) (hn : n ≤ 4*q^2) :
    ∃ J B, Near ((cols A).contract F) S (Paint.error q) J B ∧
      Holds (inQuotient p F S n) (height g) A A (J,B)
        (q^910 + q^1093) (twoPeak q C b) := by
  have hd := hp.dims
  have hq := hd.big
  obtain ⟨Y,hy,hw⟩ := Projector.contract_spec (hp.project F) ha (pow_pos (by omega) _)
    hd.rows_le hd.labels_le
  obtain ⟨J,B,hN,hm⟩ := hp.paint n hn _ g _ _ S hw.2
  rw [hy] at hN
  refine ⟨J,B,hN,(hm.runOn hw.1).weaken
    (Nat.add_le_add_right (project_cost hq) _) ?_⟩
  exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

end Rank2.Large.Assemble
