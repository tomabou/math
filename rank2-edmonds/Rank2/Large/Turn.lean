import Rank2.Large.Order
import Rank2.Large.ReplaceGrid

/-! A single trial on one of the two instances, followed by common alignment on success. -/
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


namespace Turn
open Flow
abbrev Input (d m : ℕ) (I J J' : Type) := Both (Point d)
  (Both (Point m) (Both (Original m I J) (Original m I J')))

def sample (d m : ℕ) (I J J' : Type) :
    Code (Input d m I J J') (Trial.Input d m I J') :=
  .pair .fst (.seq .snd (.seq .snd .snd))

def submit (d m : ℕ) (I J J' : Type) :
    Code (Both (Input d m I J J') (Point m)) (Meeting.In d m I J J') :=
  .pair (.seq .fst .fst) (.pair (.seq .fst (.seq .snd .fst))
    (.pair (.seq .fst (.seq .snd (.seq .snd .fst)))
      (.pair (.seq .fst (.seq .snd (.seq .snd .snd))) .snd)))

def result (u : Resources d m r G R Z) (a : Named m r) (I J J' : Type)
    [Fintype I] [Online.Numbered I] [Online.Address I] [Fintype J'] [Online.Address J'] : Bool → Code (Both (Input d m I J J') (Point m)) (Point m)
  | true => (submit d m I J J').seq (Meeting.write u a I J J')
  | false => .seq .fst (.seq .snd .fst)

def run (u : Resources d m r G R Z) (a : Named m r) (J : Type)
    (hl : Trial.Layout m r I J' a.Blocks) :
    Flow (Input d m I J J') (Point m) Bool :=
  (u.core.run hl a.marks).withData (sample d m I J J') (result u a I J J')

def peak (G : ℕ) (R Z : ℕ[X]) (d m r b : ℕ) :=
  Tame.fineHeight G R Z r d m b + Meeting.peak m r (r^3201) (r^3202) (G*(4*r^3201)) b Z

def Verdict (D : Instance m I J K) (T : Instance m I J' K) (a : Named m r)
    (t t' : Fin m → K) : Bool → Prop
  | true => ∃ y, t' = t + y ∧ Joint D T a y
  | false => low T a ∧ t' = t

theorem extra (hr : 2000 ≤ r) (hm : m ≤ r^3200) :
    Meeting.work m r (r^7205)+m*13 ≤ 88*r^8768 := by
  have h : 1 ≤ r := le_trans (by decide) hr
  have h₁ := Mono.one hm
  have h₂ : Mono r (Fintype.card (Checks r)) 1 33 :=
    Mono.one ((Nat.le_add_left ..).trans (checks_size hr))
  have h₃ : Mono r (Requests.work m (r^7205)) 46 7205 :=
    (h₁.times 3).sum ((Mono.power r _).scale 43) h
  have h₄ : Mono r (Absolute.work m) 53 6400 :=
    (h₁.times 7).sum ((h₁.times 6).sum
      (Trial.Units.mat h (h₁.times 2) (h₁.times 2) (Mono.const r 7)) h) h
  have h₅ := ((h₂.mul ((h₃.sum h₄ h).sum (Mono.const r 2) h)).sum (Mono.power r 8067) h).sum (h₁.times 13) h
  exact (h₅.shift ((by decide : 115 ≤ 2000).trans hr)).trans
    (le_trans (Nat.pow_le_pow_right h (by decide : 8068 ≤ 8768))
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 88)))

omit [DecidableEq J] [Fintype J] [Online.Address J] in
theorem run_ok (u : Resources d m r G R Z) (ha : a.Valid D.L S) (hv : a.marks.Valid T.L)
    (hd : D.Small g b) (ht : T.Small g b) (ht₀ : Stage.Bounded g h t)
    (hl : Trial.Layout m r I J' a.Blocks) (hb : 2 ≤ b) (hz : Stage.Alphabet g h z)
    (hh : h ≤ b) :
    ∃ t' f, Stage.Bounded g h t' ∧ Verdict D T a t t' f ∧
      Holds (run u a J hl) (height g) (z,t,D.data,T.data) t' f
        (11728*r^8768) (peak G R Z d m r b) := by
  obtain ⟨x,f,hx,h₁⟩ := u.core.run_ok hl hv ht (Meeting.alphabet hz hh) hb
  have hs : Meets ((sample d m I J J').run (height g) (z,t,D.data,T.data)) (z,T.data) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  cases f with
  | false =>
    have h₂ : Meets ((result u a I J J' false).run (height g) ((z,t,D.data,T.data),x)) t 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    exact ⟨t,false,ht₀,⟨hx,rfl⟩,(h₁.withData (g := result u a I J J') hs h₂).weaken
      (by omega) (by unfold peak;omega)⟩
  | true =>
    obtain ⟨t',ht',hj,hM⟩ := Meeting.write_ok u ha hd ht ht₀ hl.rows hl.cols hb hz hh
      hx.2.1 hx.2.2 hx.1
    have h₂ : Meets ((submit d m I J J').run (height g) ((z,t,D.data,T.data),x))
        (z,t,D.data,T.data,x) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    have h₃ := Code.seq_meets h₂ hM
    have hw := extra u.core.large u.core.size
    exact ⟨t',true,ht',hj,(h₁.withData (g := result u a I J J') hs h₃).weaken
      (by omega) (by unfold peak;omega)⟩

end Turn
end Rank2.Large.Batch
