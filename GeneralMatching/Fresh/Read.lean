import GeneralMatching.Schedule

/-!
# §1　独立なビット列から乱数表を読み込む

行、列、桁の順に空きのない連番を割り当てる。
各ビットは `Cmd.read` 一回で読み、三重の走査も計時する。
-/

namespace GM.Fresh
open WM.Machine WM.Machine.Code

abbrev Stream := Buffer Bool

def address (w d i j k : ℕ) := (i*w+j)*d+k

def decode (w d n : ℕ) : ℕ × ℕ × ℕ := (n/d/w,n/d%w,n%d)

private theorem unpack {m v : ℕ} (a : ℕ) (hv : v < m) : (a*m+v)/m = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hv),
    Nat.div_eq_of_lt hv, Nat.zero_add]

theorem decode_address {w d i j k : ℕ} (hj : j < w) (hk : k < d) :
    decode w d (address w d i j k) = (i,j,k) := by
  simp only [decode, address, unpack _ hk, unpack _ hj,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj]

theorem address_inj {w d i j k i' j' k' : ℕ}
    (hj : j < w) (hk : k < d) (hj' : j' < w) (hk' : k' < d)
    (e : address w d i j k = address w d i' j' k') : i = i' ∧ j = j' ∧ k = k' := by
  simpa only [decode_address hj hk, decode_address hj' hk', Prod.mk.injEq]
    using congrArg (decode w d) e

theorem address_lt {h w d i j k : ℕ} (hi : i < h) (hj : j < w) (hk : k < d) :
    address w d i j k < h*w*d := by
  have p : i*w+j < h*w := (Nat.add_lt_add_left hj _).trans_le (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi)
  exact (Nat.add_lt_add_left hk _).trans_le (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ p)

def cells (G : Graph) (r : Stream) : Coins.Table G :=
  fun i j k => r (address (2*G.n+G.m) (Coins.digits G) i j k)

abbrev Shape := ℕ × ℕ × ℕ
abbrev BitIn := ((Shape × ℕ) × ℕ) × ℕ

def bit (x : BitIn) (r : Stream) : Bool :=
  r (address x.1.1.1.2.1 x.1.1.1.2.2 x.1.1.2 x.1.2 x.2)

def word (x : (Shape × ℕ) × ℕ) (r : Stream) : List Bool :=
  (List.range x.1.1.2.2).map fun k => bit (x,k) r

def row (x : Shape × ℕ) (r : Stream) : Coins.Row :=
  (List.range x.1.2.1).map fun j => word (x,j) r

def read (x : ℕ × ℕ × ℕ) (r : Stream) : Coins.Tape :=
  (List.range x.1).map fun i => row (x,i) r

private theorem range_eq (n : ℕ) : List.range n = List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem (by simp)
  intros
  simp

theorem read_eq (G : Graph) (r : Stream) :
    read (Phase.fuel G.n,2*G.n+G.m,Coins.digits G) r = Coins.tape (cells G r) := by
  simp only [read, row, word, bit, range_eq, List.map_ofFn, Function.comp_def,
    Coins.tape, Coins.row, rows]
  rfl

namespace P
noncomputable section

def location : Code ℝ (fun x : BitIn =>
    address x.1.1.1.2.1 x.1.1.1.2.2 x.1.1.2 x.1.2 x.2) :=
  let w := arg.fst.fst.fst.snd.fst
  let d := arg.fst.fst.fst.snd.snd
  let i := arg.fst.fst.snd
  let j := arg.fst.snd
  (((i.binary w .mulI).binary j .plusI).binary d .mulI).binary arg.snd .plusI

def bit : Cmd ℝ (reading Fresh.bit) := by
  let p := Cmd.onInput location (Cmd.read (A:=Bool))
  exact p

def word : Cmd ℝ (reading Fresh.word) :=
  Cmd.readMap (b:=Fresh.bit) (arg.fst.fst.snd.snd.seq range) bit

def row : Cmd ℝ (reading Fresh.row) :=
  Cmd.readMap (b:=Fresh.word) (arg.fst.snd.fst.seq range) word

def read : Cmd ℝ (reading Fresh.read) :=
  Cmd.readMap (b:=Fresh.row) (arg.fst.seq range) row

theorem bit_time (x : BitIn) (r : Stream) : bit.time x r ≤ 100 := by
  unfold bit location
  rw [Cmd.time_onInput, Cmd.time_read]
  scalar_time
  omega

theorem word_time (h w d i j : ℕ) (r : Stream) :
    word.time (((h,w,d),i),j) r ≤ 220*(d+1) := by
  unfold word
  apply le_trans (Cmd.readMap_le _ _ _ _ 100 ?_)
  · have := range_time (W:=ℝ) d
    scalar_time
    rw [List.length_range]
    omega
  · intro k _ t
    exact bit_time _ _

theorem row_time (h w d i : ℕ) (r : Stream) :
    row.time ((h,w,d),i) r ≤ 350*(w+1)*(d+1) := by
  unfold row
  apply le_trans (Cmd.readMap_le _ _ _ _ (220*(d+1)) ?_)
  · have := range_time (W:=ℝ) w
    scalar_time
    rw [List.length_range]
    ring_nf
    omega
  · intro j _ t
    exact word_time _ _ _ _ _ _

theorem read_time (h w d : ℕ) (r : Stream) :
    read.time (h,w,d) r ≤ 500*(h+1)*(w+1)*(d+1) := by
  unfold read
  apply le_trans (Cmd.readMap_le _ _ _ _ (350*(w+1)*(d+1)) ?_)
  · have := range_time (W:=ℝ) h
    scalar_time
    rw [List.length_range]
    ring_nf
    omega
  · intro i _ t
    exact row_time _ _ _ _ _

end
end P
end GM.Fresh

