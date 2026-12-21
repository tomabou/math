import WLMI

open WLMI Finset
namespace Edges
variable {K : Type u} [Field K] {r n : ℕ}

theorem blank (A B : Tab K r n) : Common A B ∅ := by
  constructor <;> unfold Indep <;> exact linearIndependent_empty_type

theorem nothing (b : Fin n → Bool) (h : (selected b).card ≤ 0) : b = fun _ => false := by
  have g := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  funext e
  have : e ∉ selected b := by simp [g]
  simpa [selected] using this

theorem noRows (x : Input K 0 n) {y} (h : Optimal x y) :
    y = (some (fun _ => false),fun _ => false,fun _ => false) := by
  rcases y with ⟨_|b,m,f⟩
  · have hzero : Basis x.1 x.2.1 ∅ := basis_iff.mpr ⟨blank _ _,rfl⟩
    exact (h.1 ⟨∅,hzero⟩).elim
  · have hb : Basis x.1 x.2.1 (selected b) := h.1.1
    have eb := nothing b ((basis_iff.mp hb).2.le)
    have em := nothing m h.2.1.1.1.1.card_le
    have ef := nothing f h.2.2.1.1.card_le
    rw [eb,em,ef]

theorem fewCols (x : Input K r n) {y} (h : Optimal x y) (hn : n < r) : y.1 = none := by
  rcases y with ⟨_|b,m,f⟩
  · rfl
  · have hb : Basis x.1 x.2.1 (selected b) := h.1.1
    have := (basis_iff.mp hb).2
    have he : (selected b).card ≤ n := by simpa using card_le_univ (selected b)
    omega

def oneCol (K : Type u) [Field K] (a : ℝ) : Input K 1 1 :=
  (fun _ _ => 1,fun _ _ => 1,fun _ => a)

theorem chooseTrue (b : Fin 1 → Bool) (h : 1 ≤ (selected b).card) :
    b = fun _ => true := by
  have he : selected b = univ := eq_univ_of_card _ (by
    have t := card_le_univ (selected b)
    simp only [Fintype.card_fin] at t ⊢
    omega)
  funext i
  have : i ∈ selected b := by rw [he]; exact mem_univ _
  exact (mem_filter.mp this).2

theorem negative {a : ℝ} (ha : a < 0) {y} (h : Optimal (oneCol K a) y) :
    y = (some (fun _ => true),fun _ => true,fun _ => false) := by
  have he : Basis (oneCol K a).1 (oneCol K a).2.1 univ := by
    let f : Fin 1 ≃ (univ : Finset (Fin 1)) := Fintype.equivOfCardEq (by simp)
    refine ⟨f,?_⟩
    simp [oneCol]
  rcases y with ⟨_|b,m,f⟩
  · exact (h.1 ⟨univ,he⟩).elim
  · have hb : Basis (oneCol K a).1 (oneCol K a).2.1 (selected b) := h.1.1
    have eb := chooseTrue b ((basis_iff.mp hb).2.ge)
    have em := chooseTrue m (by simpa using h.2.1.2 univ (basis_iff.mp he).1)
    have ef : f = fun _ => false := by
      by_contra hn
      have hp : 1 ≤ (selected f).card := by
        by_contra hg
        exact hn (nothing _ (by omega))
      have t : wt (fun _ => a) ∅ ≤ wt (fun _ => a) (selected f) :=
        h.2.2.2 ∅ (blank _ _)
      simp [wt,chooseTrue f hp,selected] at t
      exact ha.not_ge t
    rw [eb,em,ef]

example :
    ∃ p : Setup.Compiler,
    (∀ r n, Nonempty (Tape p r n)) ∧
    ∀ (K : Type u) [Field K] [DecidableEq K],
      (∀ n (x : Input K 0 n) (w : Tape p 0 n), (run p x w).1 =
        (some (fun _ => false),fun _ => false,fun _ => false)) ∧
      (∀ r n (x : Input K r n) (w : Tape p r n), n < r → (run p x w).1.1 = none) ∧
      (∀ a : ℝ, a < 0 → ∀ w : Tape p 1 1, (run p (oneCol K a) w).1 =
        (some (fun _ => true),fun _ => true,fun _ => false)) := by
  obtain ⟨C,d,D,p,g⟩ := WLMI.uniform.{u}
  refine ⟨p,fun r n => Fintype.card_pos_iff.mp (by rw [tape_size]; positivity),?_⟩
  intro K _ _
  exact ⟨fun n x w => noRows x (((g 0 n K x).1 w).1),
    fun r n x w => fewCols x (((g r n K x).1 w).1),
    fun a h w => negative h (((g 1 1 K (oneCol K a)).1 w).1)⟩

end Edges
