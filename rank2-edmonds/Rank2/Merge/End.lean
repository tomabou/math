import Rank2.Merge.EndHeight
import Rank2.Merge.Columns
import Rank2.Fast.AvoidBound

/-! Base case for the simultaneous merge. A single nonzero entry of
one ordered product protects all denominators and all words. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Fast Polynomial Code
variable {P : ℕ[X]}
variable {Q R : ℕ[X]}

abbrev Group (t s c u r : ℕ) := Table (Fin t) (Chart s c u r)
abbrev Input (d t s c u r : ℕ) := Both (Point d) (Group t s c u r)
abbrev Proc (d t s c u r : ℕ) := Code (Input d t s c u r) (Point s)

def endpoint (t u : ℕ) (hm : 0 < m) (hd : m ≤ d)
    (p : Rope d r (Test.size c) n) (q : Down d m) : Proc d t 1 c u r :=
  (.pair .fst (.seq .snd (columns t c u r n)) : Code (Input d t 1 c u r) _).seq
    ((nonzero hm hd p q).seq (.tab fun _ => .arg))

def endW (r c n m w v : ℕ) := n*columnW r c + w+v+12*m+7

def Endpoint (p : Proc d t 1 c u r) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ)
    (z : Fin d → K) (a : Fin t → Chart 1 c u r K),
    Stage.Alphabet g b z → (∀ i, Good g h (a i)) →
    ∃ y, Meets (p.run (height g) (z,a)) y w (P.eval (b+h+t+u)) ∧
      (∀ j, y j ∈ Set.range z) ∧ ∀ i, Holds (a i) y

theorem endpoint_ok (hn : Dyad n) (hm : 0 < m) (hd : m ≤ d)
    (hs : Test.size c*n ≤ m) (ht : t*(u+1) ≤ n)
    {p : Rope d r (Test.size c) n} {q : Down d m}
    (hp : BuildsRope p w P) (he : Evaluates q v Q)
    (hR : ∀ b h, endH P Q b r c n m h ≤ R.eval (b+h+t+u)) :
    Endpoint (endpoint t u hm hd p q) (endW r c n m w v) R := by
  intro K _ _ g b h z a hz ha
  let L := val (columns t c u r n) a
  have h₀ : Meets ((Code.fst : Code (Input d t 1 c u r) _).run (height g) (z,a)) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((Code.snd : Code (Input d t 1 c u r) _).run (height g) (z,a)) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hc := columns_cost a n ha
  have hne : ribbon L 0 0 ≠ 0 := by
    rw [columns_ok a ht]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => cert_ne (a i) (ha i).2.2.2.2
  obtain ⟨x,hx,hxz,hx'⟩ := nonzero_ok hn hm hd hs hp he hz (a:=L)
    (h:=loadW c*(h+1)) (fun i => hc.low i) hne
  have h₂ : Meets ((Code.tab (fun _ : Fin 1 => (.arg : Code Scalar Scalar))).run (height g) x)
      (fun _ => x) 2 0 := by
    simpa only [Fintype.card_fin] using Code.tab_meets (fun _ : Fin 1 =>
      (show Meets ((Code.arg : Code Scalar _).run (height g) x) x 0 0 from ⟨rfl,le_rfl,le_rfl⟩))
  refine ⟨_,(seq_meets (pair_meets h₀ (seq_meets h₁ hc.run)) (seq_meets hx h₂)).weaken
    (by unfold endW; omega) (le_trans ?_ (hR b h)),fun _ => hxz,?_⟩
  · unfold endH; omega
  · rw [columns_ok a ht,eval_prod] at hx'
    exact fun i => cert_ok (a i) (Finset.prod_ne_zero_iff.mp hx' i (Finset.mem_univ i))

def endC (r c : ℕ) (D V e : ℝ) :=
  2*(columnW r c:ℝ)+D*2^e+V*(capacity c:ℝ)^e+12*capacity c+7

theorem end_work {D V e : ℝ} (he : 1 ≤ e) (hD : 0 < D) (hV : 0 < V)
    (hn : n ≤ 2*l) (hm : m ≤ capacity c*l) (hl : 0 < l)
    (hw : (w:ℝ) ≤ D*(n:ℝ)^e) (hv : (v:ℝ) ≤ V*(m:ℝ)^e) :
    (endW r c n m w v:ℝ) ≤ endC r c D V e*(l:ℝ)^e := by
  have hi : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hh := growing he hl
  have hn' : (n:ℝ) ≤ 2*(l:ℝ) := by exact_mod_cast hn
  have h₁ := mul_le_mul_of_nonneg_right (hn'.trans (mul_le_mul_of_nonneg_left hh (by norm_num)))
    (Nat.cast_nonneg (α := ℝ) (columnW r c))
  have h₂ := (Nat.cast_le (α := ℝ) |>.mpr hm)
  rw [Nat.cast_mul] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  have hu := bound_scale (by linarith : 0 ≤ e) hD.le hn hw
  have ht := bound_scale (by linarith : 0 ≤ e) hV.le hm hv
  unfold endW endC
  push_cast at hu ⊢
  linarith only [h₁,h₃,hu,ht,hi,hh]

theorem endpoints (r c : ℕ) (hε : 0 < ε) :
    ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d t u : ℕ, l*space t u ≤ d →
      ∃ (p : Proc d t 1 c u r) (w : ℕ), Endpoint p w P ∧
        (w:ℝ) ≤ D*(space t u:ℝ)^(1+ε) := by
  obtain ⟨a,D,P,hD,hf⟩ := family hε
  obtain ⟨l,V,Q,hV,he⟩ := multipoint hε
  have hs : 1 < 1+ε := by linarith
  have hc : 0 < Test.size c := Nat.succ_pos _
  obtain ⟨U,hU,hu⟩ := ropes r hs hD hc
  obtain ⟨R,hR⟩ := end_bits P Q r c
  refine ⟨a+l+capacity c,endC r c U V (1+ε),R,by unfold endC; positivity,?_⟩
  intro d t u hd
  have hi : 0 < space t u := by unfold space width; positivity
  have hlo := (Nat.le_mul_of_pos_right _ hi).trans hd
  obtain ⟨n,hn,hln,hhn⟩ := pad _ hi
  obtain ⟨m,hm,hlm,hhm⟩ := pad _ (Nat.mul_pos hc hn.pos)
  have hm' : m ≤ capacity c*space t u := hhm.trans
    ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hhn)).trans_eq (by unfold capacity; ring))
  have hmd : m ≤ d := hm'.trans ((Nat.mul_le_mul_right _ (by omega : capacity c ≤
    a+l+capacity c)).trans hd)
  have ht : t*(u+1) ≤ n := by
    apply le_trans _ hln
    unfold space width
    rw [Nat.add_comm u]
    gcongr
    omega
  obtain ⟨p,w,hp,hw⟩ := hu _ P (hf d (by omega)) n hn
  obtain ⟨e,v,hev,hv⟩ := he d m (by omega) hm
  exact ⟨_,_,endpoint_ok hn hm.pos hmd hlm ht hp hev (hR t u n m hhn hm'),
    end_work hs.le hU hV hhn hm' hi hw hv⟩

end Rank2.Merge
