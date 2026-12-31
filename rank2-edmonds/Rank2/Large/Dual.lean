import Rank2.Large.Order
import Rank2.Large.Turn

/-! Run the secondary instance only when the ordinary response did not meet the target. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Numbered I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace Dual
open Flow

abbrev Input (d m : ℕ) (I J : Type) := Both (Point d) (Both (Point m) (Original m I J))

def copy (d m : ℕ) (I J : Type) : Code (Input d m I J) (Turn.Input d m I J J) :=
  .pair .fst (.pair (.seq .snd .fst) (.pair (.seq .snd .snd) (.seq .snd .snd)))

def attach (k : Scheme N w H G) (a : Named m r) (d : ℕ)
    (I J : Type) [Fintype I] [Online.Numbered I] [Online.Address I] [DecidableEq I] :
    Code (Input d m I J) (Turn.Input d m I J a.A) :=
  .pair .fst (.pair (.seq .snd .fst)
    (.pair (.seq .snd .snd) (.seq (.seq .snd .snd) (Secondary.code k a I J))))

omit [DecidableEq J] [Fintype J] [Online.Address J] in
theorem attach_ok (u : Resources d m r G R Z) (ha : a.Valid D.L S)
    (hd : D.Small g b) (hi : Fintype.card I ≤ 4*width m) (z : Fin d → K) (t : Fin m → K) :
    ∃ E : Matrix a.F I K, E * pick D.L a.F = 1 ∧
      (secondary D a E).Small g (roof (r^3201) (r^3202) (G*(4*r^3201)) b 8) ∧
      Meets ((attach u.full a d I J).run (height g) (z,t,D.data))
        (z,t,D.data,(secondary D a E).data) (24*r^7205)
        (roof (r^3201) (r^3202) (G*(4*r^3201)) b 8) := by
  obtain ⟨E,he,hT,hc⟩ := Secondary.code_ok u.full hd (u.core.terminal hi) u.core.slots ha.good
  let ξ : Input d m I J K := (z,t,D.data)
  have hz : Meets ((Code.fst : Code (Input d m I J) _).run (height g) ξ) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ht : Meets (((Code.snd.seq .fst) : Code (Input d m I J) _).run (height g) ξ) t 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hD : Meets (((Code.snd.seq .snd) : Code (Input d m I J) _).run (height g) ξ)
      D.data 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨E,he,hT,(pair_meets hz (pair_meets ht (pair_meets hD (Code.seq_meets hD hc)))).weaken
    (by omega) (by omega)⟩

def respond (u : Resources d m r G R Z) (a : Named m r) (hi : Fintype.card I ≤ 4*width m)
    (J : Type) (ha : a.Fit) :
    Bool → Flow (Both (Input d m I J) (Point m)) (Point m) Bool
  | true => .exec .snd true
  | false => (Turn.run u a J (a.layout ha hi a.inner_size)).pre (.seq .fst (attach u.full a d I J))

def run (u : Resources d m r G R Z) (a : Named m r)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m) (ha : a.Fit) :
    Flow (Input d m I J) (Point m) Bool :=
  ((Turn.run u a J (a.layout ha hi hj)).pre (copy d m I J)).keep.bind (respond u a hi J ha)

def Verdict (D : Instance m I J K) (a : Named m r) (E : Matrix a.F I K)
    (S : Finset (Fin m)) (t t' : Fin m → K) : Bool → Prop
  | true => ∃ y, t' = t + y ∧ Benefit D a E S y
  | false => low D a ∧ low (secondary D a E) a ∧ t' = t

def cap (r G b : ℕ) := roof (r^3201) (r^3202) (G*(4*r^3201)) b 8

def peak (G : ℕ) (R Z : ℕ[X]) (d m r b : ℕ) :=
  cap r G b + Turn.peak G R Z d m r (cap r G b)

set_option maxHeartbeats 600000 in
theorem run_ok (u : Resources d m r G R Z) (ha : a.Valid D.L S) (hd : D.Small g b)
    (ht : Stage.Bounded g h t) (hz : Stage.Alphabet g h z)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (hb : 2 ≤ b) (hh : h ≤ b) :
    ∃ t' f, ∃ E : Matrix a.F I K, E * pick D.L a.F = 1 ∧ Stage.Bounded g h t' ∧
      Verdict D a E S t t' f ∧ Holds (run u a hi hj ha.fits) (height g) (z,t,D.data) t' f
        (23480*r^8768) (peak G R Z d m r b) := by
  obtain ⟨E,he,hT,hE⟩ := attach_ok u ha hd hi z t
  have hv := ha.marks.valid ha.data.parts
  have hv' := ha.marks.corrected ha.data.parts he
  have hb' : b ≤ cap r G b := roof_mono _ _ _ _ (Nat.zero_le 8)
  have hd' : D.Small g (cap r G b) :=
    ⟨hd.1.mono hb',hd.2.1.mono hb',hd.2.2.mono hb'⟩
  obtain ⟨x,f,hx,hv₁,h₁⟩ := Turn.run_ok u ha hv hd' hd' ht (a.layout ha.fits hi hj)
    (hb.trans hb') hz (hh.trans hb')
  have hc : Meets ((copy d m I J).run (height g) (z,t,D.data)) (z,t,D.data,D.data) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hc' := (h₁.pre hc).keep
  cases f with
  | true =>
    obtain ⟨y,hy,hJ⟩ := hv₁
    have hp : Holds (respond u a hi J ha.fits true) (height g) ((z,t,D.data),x) x true 0 0 :=
      exec_spec ⟨rfl,le_rfl,le_rfl⟩ _
    exact ⟨x,true,E,he,hx,⟨_,hy,hJ.first ha E⟩,
      (hc'.bind (f := respond u a hi J ha.fits) hp).weaken (by omega)
        (by unfold peak; omega)⟩
  | false =>
    obtain ⟨y,f,hy,hv₂,h₂⟩ := Turn.run_ok (T := secondary D a E) (b := cap r G b) u ha hv' hd' hT ht (a.layout ha.fits hi a.inner_size)
      (hb.trans hb') hz (hh.trans hb')
    have hp : Meets ((Code.fst : Code (Both (Input d m I J) (Point m)) _).run
        (height g) ((z,t,D.data),x)) (z,t,D.data) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    have run₂ := h₂.pre (Code.seq_meets hp hE)
    have hw := Nat.pow_le_pow_right u.core.one (by decide : 7205 ≤ 8768)
    have hf := hc'.bind (f := respond u a hi J ha.fits) run₂
    refine ⟨y,f,E,he,hy,?_,hf.weaken (by omega) (by unfold peak cap at *; omega)⟩
    cases f with
    | true =>
      obtain ⟨y',hy',hJ⟩ := hv₂
      exact ⟨_,hy',hJ.second ha⟩
    | false =>
      exact ⟨hv₁.1,hv₂⟩

end Dual
end Rank2.Large.Batch
