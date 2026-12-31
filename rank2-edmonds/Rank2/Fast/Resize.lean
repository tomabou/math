import Rank2.Fast.Key

/-! Vectors are read with zero extension and converted to arbitrary
lengths. Zero padding has no effect on the represented polynomial. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code

def resize (m : ℕ) (a : Fin n → K) : Fin m → K := vec m (poly a)

theorem poly_resize (a : Fin n → K) (hm : n ≤ m) : poly (resize m a) = poly a :=
  ((poly_short a).mono hm).encode

theorem resize_conv (a b : Fin n → K) (hm : n ≤ m) :
    resize (2*n) (conv (resize m a) (resize m b)) = conv a b := by
  have ht := (short_prod (resize m a) (resize m b)).encode
  unfold resize conv
  unfold resize at ht
  rw [ht,(poly_short a |>.mono hm).encode,(poly_short b |>.mono hm).encode]

variable {A : Wire}

def access (a : Code A (Point n)) (j : ℕ) : Code A Scalar :=
  if h : j < n then atIdx a ⟨j,h⟩ else .lit false

def reshape (m : ℕ) (a : Code A (Point n)) : Code A (Point m) :=
  .tab fun i => access a i.val

variable [DecidableEq K] {p : Code A (Point n)} {x : A K} {a : Fin n → K}

theorem access_ok (hp : Meets (p.run (height g) x) a 0 0) (ha : Stage.Bounded g h a)
    (hh : 2 ≤ h) (j : ℕ) : Cell g (access p j) x ((poly a).coeff j) 2 h := by
  rw [poly_peek,access,peek]
  split
  · exact ⟨(atIdx_meets _ hp).weaken le_rfl (Nat.zero_le _),ha _⟩
  · exact (Cell.zero _ _).relax (by decide) hh

theorem reshape_ok (hp : Meets (p.run (height g) x) a 0 0)
    (ha : Stage.Bounded g h a) (hh : 2 ≤ h) (m : ℕ) :
    Meets ((reshape m p).run (height g) x) (resize m a) (m*4) h ∧
      Stage.Bounded g h (resize m a) :=
  Cell.vector (fun i : Fin m => access_ok hp ha hh i.val)

abbrev Args (d n : ℕ) := Both (Point d) (Pair n)
abbrev Conv (d n : ℕ) := Code (Args d n) (Point (2*n))

def extend (hd : 2*k ≤ d) (q : Inv k) (p : MulProc k m) (n : ℕ) : Conv d n :=
  (.pair (.seq .fst (key hd q))
    (.pair (reshape m (.seq .snd .fst)) (reshape m (.seq .snd .snd))) :
      Code (Args d n) (Inp k m)).seq (p.seq (reshape (2*n) .arg))

def Multiplies (q : Conv d n) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (a c : Fin n → K), Stage.Alphabet g b z → Stage.Bounded g h a → Stage.Bounded g h c →
    Meets (q.run (height g) (z,a,c)) (conv a c) w (P.eval (b+n+h))

def MulSpeed (ε : ℝ) :=
  ∃ (s : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d n : ℕ, s ≤ d → 0 < n → ∃ (q : Conv d n) (w : ℕ),
      Multiplies q w P ∧ (w:ℝ) ≤ D*(n:ℝ)^(1+ε)

theorem extend_ok {p : MulProc k m} {q : Inv k} {w' G : ℕ}
    (hq : Elim.Gauss q w' (4*(2*k)) G) (hd : 2*k ≤ d) (hn : n ≤ m)
    (hp : Valid p w u) (hu : 1 ≤ u)
    (hP : ∀ b h : ℕ, u*(keyH k G b+h) ≤ P.eval (b+n+h)) :
    Multiplies (extend hd q p n) (keyW k w'+16*m+w) P := by
  intro K _ _ g b h z a c hz ha hc
  let x : Args d n K := (z,a,c)
  let H := keyH k G b + h
  have hh : 2 ≤ H := by unfold H keyH; omega
  have hv : b ≤ H := by unfold H keyH; omega
  have hb : h ≤ H := by unfold H; omega
  obtain ⟨W,h₀,hW,hW'⟩ := key_ok hq hd hz
  have h₁ : Meets ((Code.fst : Code (Args d n) _).run (height g) x) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((.seq .snd .fst : Code (Args d n) _).run (height g) x) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Meets ((.seq .snd .snd : Code (Args d n) _).run (height g) x) c 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨ha',ha''⟩ := reshape_ok h₂ (ha.mono hb) hh m
  obtain ⟨hc',hc''⟩ := reshape_ok h₃ (hc.mono hb) hh m
  have hy := pair_meets (seq_meets h₁ h₀) (pair_meets ha' hc')
  obtain ⟨ht,ht'⟩ := hp K g H (nodes z hd) W _ _ hh (fun _ => (hz.2 _).trans hv)
    (hW.mono (Nat.le_add_right ..)) hW' ha'' hc''
  let r := conv (resize m a) (resize m c)
  have hi : Meets ((Code.arg : Code (Point (2*m)) _).run (height g) r) r 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hH : H ≤ u*H := Nat.le_mul_of_pos_left _ hu
  have he := (reshape_ok hi ht' (hh.trans hH) (2*n)).1
  unfold r at he
  rw [resize_conv a c hn] at he
  have hu' : u*H ≤ P.eval (b+n+h) := hP b h
  exact (seq_meets hy (seq_meets ht he)).weaken (by omega) (by unfold H at *; omega)

end Rank2.Fast

