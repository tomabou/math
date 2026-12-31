import Rank2.Direct.Jet

/-! At a minimal collision, both leading rows already belong, after
projection, to the original space. There is no valuation on the field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal
variable {v u a b : Line m → K} {e r : Line m}
variable {p q n k : ℕ}

theorem Parallel.carry (h : Parallel v u) (hu : u ≠ 0) (hr : v r ≠ 0) : u r ≠ 0 := by
  intro he
  apply hu
  funext e
  have hl := h r e
  rw [he,mul_zero] at hl
  exact (mul_eq_zero.mp hl).resolve_left hr

@[simp] theorem cut2 (v : T → K) (s : Support m) : cut (cut v s) s = cut v s := by
  funext r; cases hr : s r.1 <;> simp [cut,hr]

theorem ClassAt.touches (h : ClassAt B D i s) (hv : Quiet B D v)
    (hu : Quiet B D u) (hne : cut u s ≠ 0) (hi : ¬ Hits u i)
    (hh : Hits (jet B x v p) i) :
    ∃ r : T, x r.1 ≠ 0 ∧ cut u s r ≠ 0 := by
  by_contra! hx
  have hz : ∀ w, Quiet B D w → ∀ r : T, x r.1 ≠ 0 → cut w s r = 0 := by
    intro w hw r hr
    by_contra he
    exact (h.line hw hu).carry hne he (hx r hr)
  have hq := quiet_still h hv hz p
  obtain ⟨d,hd⟩ := hh
  have : cut u s (i,d) ≠ 0 := (h.line hq hu).carry hne (by simpa [cut,h.mem] using hd)
  exact hi ⟨d,(cut_hit this).2⟩

def EarlierFree (B : Matrix T T K) (x y : Fin m → K) (a b : T → K) (p q : ℕ) :=
  ∀ j : Fin m, x j ≠ 0 → ¬ Hits a j → ∀ n k, n < p → k < q →
    Hits (jet B x a n) j → ¬ Hits (jet B y b k) j

theorem ClassAt.meet (h : ClassAt B D i s) (ha : Quiet B D a) (hb : Quiet B D b)
    (hdis : ∀ j, y j ≠ 0 → ¬ Hits a j)
    (he : EarlierFree B x y a b p q) (hp : Lead B x a i p) (hq : Lead B y b i q) :
    First B x a s p ∧ First B y b s q := by
  obtain ⟨n,hn,hn'⟩ := hp.first h.mem
  obtain ⟨k,hk,hk'⟩ := hq.first h.mem
  have hnv := hn'.quiet h ha
  have hkv := hk'.quiet h hb
  have hl : Parallel (cut (jet B x a n) s) (cut (jet B y b k) s) := by
    have hd := h.line hnv hkv
    simpa only [cut2] using hd
  by_cases hn₀ : n = p
  · subst n
    have : q ≤ k := by
      apply hq.le
      obtain ⟨c,hc⟩ := hp.hit
      exact ⟨c,(cut_hit (hl.carry hk'.ne (r:=(i,c)) (by simpa [cut,h.mem] using hc))).2⟩
    exact ⟨hn',le_antisymm hk this ▸ hk'⟩
  have hln : n < p := lt_of_le_of_ne hn hn₀
  have hz : ¬ Hits (jet B x a n) i := hp.low _ hln
  have hlk : k < q := by
    refine lt_of_le_of_ne hk ?_
    rintro rfl
    obtain ⟨c,hc⟩ := hq.hit
    exact hz ⟨c,(cut_hit (hl.symm.carry hn'.ne (r:=(i,c)) (by simpa [cut,h.mem] using hc))).2⟩
  have ha₀ : cut a s = 0 := by
    by_contra hh
    have ha' : ¬ Hits a i := by simpa only [jet_zero] using hp.low 0 (by omega)
    obtain ⟨r,hr,hr'⟩ := h.touches hb ha hh ha' hq.hit
    exact hdis _ hr ⟨r.2,(cut_hit hr').2⟩
  obtain ⟨r,hr,hr'⟩ := h.touches ha hnv (by
    rw [cut2]; exact hn'.ne) (by
      rintro ⟨c,hc⟩
      exact hz ⟨c,(cut_hit hc).2⟩) hp.hit
  have hrn := (cut_hit hr').2
  have hrk := hl.carry hk'.ne hrn
  exact (he r.1 hr (fun h' => h'.in_cut (cut_hit hrn).1 ha₀) n k hln hlk
    ⟨r.2,(cut_hit hrn).2⟩ ⟨r.2,(cut_hit hrk).2⟩).elim

end Rank2.Reach
