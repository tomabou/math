import NR15.Sponsor.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}

structure SetUp (S H : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ)
    (n h t : ℕ) (a : Mem Bool) : Prop extends DAG S H w e where
  mask : ∀ i ∈ S, a i = true ↔ i ∈ H
  inside : ∀ i ∈ S, i < n
  depth : n < 2^h
  rate : 0 < t

structure Cache (S H : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ)
    (n h t : ℕ) (p : Mem ℕ) (b : Pin) : Prop where
  valid : Valid n h b
  heavy : ∀ i ∈ H, lead h b i ∈ H
  path : ∀ i ∈ H, Path S w e t p i (lead h b i)

theorem lead_clear : lead h clear = id := by
  rw [clear,lead_start]
  funext i; rfl

theorem Cache.empty (D : DAG S H w e) (z : n < 2^h) : Cache S H w e n h t p clear :=
  ⟨valid_start z (fun _ _ => le_rfl) (fun _ _ => rfl),
    by rw [lead_clear];exact fun _ g => g,by rw [lead_clear];exact fun _ g => .refl (D.sub g)⟩

def stems (H : Finset ℕ) (h : ℕ) (b : Pin) := H.filter fun i => lead h b i = i

theorem Cache.root (C : Cache S H w e n h t p b) (v : i < n) :
    lead h b (lead h b i) = lead h b i := lead_eq (C.valid.eq i v)

theorem Cache.join (D : SetUp S H w e n h t a) (C : Cache S H w e n h t p b)
    (v : i ∈ H) (y : j ∈ H) (r : lead h b i = i) (l : j < i) (z : Path S w e t p i j) :
    Cache S H w e n h t p (link h b i j) ∧
      (stems H h (link h b i j)).card < (stems H h b).card := by
  have vi := D.inside _ (D.sub v)
  have yj := D.inside _ (D.sub y)
  have m : min (lead h b i) (lead h b j) = lead h b j := by
    rw [r];exact min_eq_right ((C.valid.low _ yj).trans l.le)
  have same (k) (u : k ∈ H) : lead h (link h b i j) k = lead h b k ∨
      lead h b k = i ∧ lead h (link h b i j) k = lead h b j := by
    have g := D.inside _ (D.sub u)
    by_cases b₀ : near (key h b) i j k
    · have x := (C.valid.linked vi yj g b₀).trans m
      exact b₀.elim (fun q => .inr ⟨(lead_eq q).trans r,x⟩)
        (fun q => .inl (x.trans (lead_eq q).symm))
    exact .inl (C.valid.apart vi yj g b₀)
  refine ⟨⟨C.valid.join vi yj,?_,?_⟩,?_⟩
  · intro k u
    rcases same k u with f|⟨_,f⟩
    · rw [f];exact C.heavy _ u
    rw [f];exact C.heavy _ y
  · intro k u
    rcases same k u with f|⟨g,f⟩
    · rw [f];exact C.path _ u
    rw [f];exact (C.path _ u).trans (by rw [g];exact z.trans (C.path _ y))
  apply card_lt_card
  constructor
  · intro k u
    obtain ⟨w₀,v₀⟩ := mem_filter.mp u
    refine mem_filter.mpr ⟨w₀,?_⟩
    rcases same k w₀ with f|⟨g,f⟩
    · exact f.symm.trans v₀
    have e₀ := C.valid.low k (D.inside _ (D.sub w₀))
    have e₁ := C.valid.low j yj
    omega
  intro u
  have x := (mem_filter.mp (u (mem_filter.mpr ⟨v,r⟩))).2
  rw [C.valid.linked vi yj vi (Or.inl rfl),m] at x
  exact l.not_ge (x ▸ C.valid.low j yj)


end NR15.Sponsor
