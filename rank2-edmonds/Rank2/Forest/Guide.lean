import Rank2.Forest.Memo

/-!
# A constant-size instruction for extracting a discrepancy

Each excluded component supplies a pair of active sites and at most
two actual columns. A row agreeing with a nonzero multiple of the
prediction there violates a coefficient on that pair. For an external
instruction no value is required of the row at the other site.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {J K : Type} [Field K] {B D : Support m} {T : Tree B}
    {a : Left m K} {b : Right m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {i j : Fin m} {c d : J}

abbrev Trio (J : Type) := Option Bool → Option J

def only (c : Option J) : Trio J := fun _ => c

def twin (c d : J) : Bool → J := fun v => if v then d else c

def three (c d : J) : Trio J := Option.map (twin c d)

def Miss (a : Left m K) (C : Mid m K) (b : Right m K) (R : Matrix (Line m) J K)
    (p : Trio J) (i j : Fin m) :=
  ∃ e, ¬Local a C (Forest.extend b (actual R) (p e)) (pairMask i j)

theorem Miss.breach {p : Trio J} (h : Miss a C b R p i j) : Breach a C b R i j := by
  obtain ⟨e,he⟩ := h
  exact ⟨_,he⟩

theorem Miss.replace {p : Trio J} {a' : Left m K} (h : Miss a C b R p i j)
    (hi : row a' i = row a i) (hj : row a' j = row a j) :
    Miss a' C b R p i j := by
  obtain ⟨e,he⟩ := h
  refine ⟨e,fun h' => he (local_rescale h' (fun _ hs => hs) (x := 1) (y := 1) ?_ (by simp))⟩
  intro k hk
  rw [one_smul]
  rcases pair_cases hk with rfl|rfl <;> exact Eq.symm (by assumption)

structure Guide (m : ℕ) (J : Type) where
  i : Fin m
  j : Fin m
  probes : Trio J

structure Directs (D : Support m) (T : Tree B) (C : Mid m K) (b : Right m K)
    (R : Matrix (Line m) J K) (G : Guide m J) : Prop where
  first : B G.i = true
  second : D G.j = true
  fail : ∀ (z : Left m K) (x : K), x ≠ 0 →
    row z G.i = x • row (T.predicted C b) G.i →
    (B G.j = true → row z G.j = x • row (T.predicted C b) G.j) →
    Miss z C b R G.probes G.i G.j

theorem direct_inner (hd : Inside B D) (hi : B i = true) (hj : B j = true)
    (h : ¬Local (T.predicted C b) C (actual R c) (pairMask i j)) :
    Directs D T C b R ⟨i,j,only (some c)⟩ := by
  refine ⟨hi,hd _ hj,?_⟩
  intro z x hx hu hv
  refine ⟨none,fun he => h (local_rescale he (fun _ e => e) (x := x⁻¹) (y := 1) ?_ (fun _ _ => by rw [one_smul]; rfl))⟩
  intro k hk
  have eq : row z k = x • row (T.predicted C b) k := by
    rcases pair_cases hk with rfl|rfl
    · exact hu
    · exact hv hj
  rw [eq,inv_smul_smul₀ hx]

theorem pair_live (hl : Live D b) (hi : D i = true) (hj : D j = true) :
    Live (pairMask i j) b := fun k hk =>
  hl _ (by rcases pair_cases hk with rfl|rfl <;> assumption)

theorem pass_three (hl : Live (pairMask i j) b) (h : ¬Miss a C b R (three c d) i j) :
    Tests (pairMask i j) a C b (actual R ∘ twin c d) :=
  ⟨hl,by_contradiction (fun hn => h ⟨none,hn⟩),
    fun v => by_contradiction (fun hn => h ⟨some v,hn⟩)⟩

theorem direct_outer (hd : Inside B D) (hl : Live D b) (ho : T.Oriented C b)
    (hi : B i = true) (hj : D j = true) (hne : i ≠ j)
    (he : Exterior C (actual R ∘ twin c d) i j)
    (hz : orient C b i j = 0 ∨ orient C b j i = 0) :
    Directs D T C b R ⟨i,j,three c d⟩ := by
  refine ⟨hi,hj,?_⟩
  intro z x hx hu _
  have hT := T.active ho (fun k hk => hl k (hd k hk))
  have hn : row z i ≠ 0 := hu.symm ▸ smul_ne_zero hx (hT i hi).1
  by_contra hm
  have ht := pass_three (pair_live hl (hd i hi) hj) hm
  obtain ⟨h₁,h₂⟩ := (ht.exterior (by simp [pairMask]) (by simp [pairMask]) hne he).resolve_left hn
  exact hz.elim h₁ h₂

theorem direct_self (hd : Inside B D) (hl : Live D b) (ho : T.Oriented C b)
    (hi : B i = true) (he : Witness C (actual R ∘ twin c d) i i) :
    Directs D T C b R ⟨i,i,three c d⟩ := by
  refine ⟨hi,hd _ hi,?_⟩
  intro z x hx hu _
  have hT := T.active ho (fun k hk => hl k (hd k hk))
  have hn : row z i ≠ 0 := hu.symm ▸ smul_ne_zero hx (hT i hi).1
  by_contra hm
  exact hn ((pass_three (pair_live hl (hd i hi) (hd i hi)) hm).forbid_self
    (by simp [pairMask]) he)

end Rank2.Forest
