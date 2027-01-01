import FastLDMI.Blocking.TableIndex
import FastLDMI.Blocking.PlateRun

/-! Construct the visible and hidden slot tables. Each dictionary
insertion executes both trie writes. Source and step slots are the
only slots with a key. -/
namespace FastLDMI.Blocking.Emit.Dir
open LDMI MM Sparse
variable {V U E K : Type} [DecidableEq V] [Field K] [DecidableEq K] {m n d : ℕ}


abbrev Row (V E : Type) := Option (Slot V E × Bool)
abbrev Question (V E : Type) := ℕ × Row V E
abbrev Found (V E : Type) := Question V E × Slot V E × Bool

open Chip in
def identify : Chip K (Question V E) (Option (V × ℕ)) :=
  let row : Chip K (Found V E) (Slot V E × Bool) := snd
  let c := row.left.left
  let limit : Chip K (Found V E) ℕ := fst.left
  let step := (snd.lt limit.up).branch (c.up.pair snd.inc).some empty
  let key := row.left.right.role (c.pair init).some step empty
  snd.opt empty (row.right.branch empty key)

omit [DecidableEq V] in
theorem identify_spec (m : ℕ) (r : Row V E) :
    let b := (identify (K:=K)).run (m,r)
    b.value = Deck.search m r ∧ b.cost ≤ 100 := by
  constructor
  · simp only [Chip.value,identify,Chip.opt,Chip.role,Chip.branch,Chip.lt,
      Chip.init,Chip.inc,Chip.some,Chip.empty,Chip.up,Chip.left,Chip.right,Chip.op,
      Chip.via,Chip.fst,Chip.snd,Chip.pair,Chip.atom]
    rcases r with _|⟨⟨c,_|k|⟨k,e⟩⟩,b⟩
    · rfl
    all_goals cases b <;> simp [Deck.search]
  apply (Chip.cost ..).trans
  simp only [identify,Chip.cap,Chip.opt,Chip.role,Chip.branch,Chip.lt,
      Chip.init,Chip.inc,Chip.some,Chip.empty,Chip.up,Chip.left,Chip.right,Chip.op,
      Chip.via,Chip.fst,Chip.snd,Chip.pair,Chip.atom,Wire.cap,Op.work]
  decide

variable (K)

def fill (e : V ≃ Fin d) (m : ℕ) (p : U → Row V E) :
    List U → Result (Table V U)
  | [] => ⟨fun _ => none,2+1+2+2⟩
  | i::L =>
    let t := fill e m p L
    let s := (identify (K:=K)).run (m,p i)
    match s.value with
    | none => ⟨t.value,2+2+1+t.cost+1+2+s.cost+2+1⟩
    | some (c,j) =>
      let z := put e m t.value c j i
      ⟨z.value,2+2+1+t.cost+1+2+s.cost+2+3+5+z.cost⟩

theorem fill_spec (e : V ≃ Fin d) (m : ℕ) (p : U → Row V E) (L : List U) :
    let r := fill K e m p L
    r.value = Deck.index (fun i => Deck.search m (p i)) L ∧
    r.cost ≤ 7+5*L.length*priceAt m d := by
  induction L with
  | nil => exact ⟨rfl,by simp [fill]⟩
  | cons i L ih =>
    obtain ⟨a,b⟩ := ih
    obtain ⟨g,t⟩ := identify_spec (K:=K) m (p i)
    have z := price_pos m d
    simp only [fill,g,a,List.length_cons,Nat.mul_succ,Nat.add_mul,Deck.index]
    cases w : Deck.search m (p i) with
    | none => exact ⟨rfl,by simp only; omega⟩
    | some r =>
      rcases r with ⟨c,j⟩
      have := put_le e m (Deck.index (fun i => Deck.search m (p i)) L) c j i
      exact ⟨put_value e (fits m p L) (Deck.search_bound w) _ _,by simp only; omega⟩

def rowAt (m : ℕ) (r : Array (Slot V E)) (i : Deck.Addr m) : Result (Row V E) :=
  if i.val < m then
    match r[i.val]? with
    | some w => ⟨some (w,false),1+1+1+1+1+2+1+2+2⟩
    | none => ⟨none,1+1+1+1+1+2+1⟩
  else
    match r[i.val-m]? with
    | some w => ⟨some (w,true),1+1+1+1+1+1+2+1+2+2⟩
    | none => ⟨none,1+1+1+1+1+1+2+1⟩

omit [DecidableEq V] in
theorem rowAt_spec (Z : List (Slot V E)) (i : Deck.Addr Z.length) :
    let b := rowAt Z.length (Seq.pack Z).value i
    b.value = Deck.reader Z i ∧ b.cost ≤ 13 := by
  simp only [rowAt,Seq.pack_read,Deck.reader]
  split <;> split <;> rename_i e <;> rw [e] <;> exact ⟨rfl,of_decide_eq_true rfl⟩

def swap (m : ℕ) (i : Deck.Addr m) : Result (Deck.Addr m) :=
  if i.val < m then ⟨Deck.addr m i.val true,1+1+1+1+1+1+1+1⟩
  else ⟨Deck.addr m (i.val-m) false,1+1+1+1+1+1+1+1+1⟩

theorem swap_spec (m : ℕ) (i : Deck.Addr m) :
    (swap m i).value = Deck.flip m i ∧ (swap m i).cost ≤ 9 := by
  unfold swap Deck.flip
  split <;> exact ⟨rfl,of_decide_eq_true rfl⟩

structure Image (V E : Type) (m : ℕ) where
  read : Deck.Addr m → Row V E
  mate : Deck.Addr m → Deck.Addr m
  dir : Table V (Deck.Addr m)

def state (Z : List (Slot V E)) : Image V E Z.length :=
  ⟨Deck.reader Z,Deck.flip Z.length,Deck.directory Z⟩

def Image.model (s : Image V E m) : Deck V E (Deck.Addr m) where
  read := s.read
  mate := s.mate
  atStep c k := (s.dir (c,k+1)).getD (Deck.blank m)
  origin c := s.dir (c,0)

theorem state_model (Z : List (Slot V E)) : (state Z).model = Deck.supply Z := rfl

def image (e : V ≃ Fin d) (Z : List (Slot V E)) : Result (Image V E Z.length) :=
  let a := Seq.pack Z
  let n := Z.length+Z.length+1
  let r := tabulate (.given n) (rowAt Z.length a.value)
  let v := tabulate (.given n) (swap Z.length)
  let u := Seq.all n
  let w := fill K e Z.length r.value u.value
  ⟨⟨r.value,v.value,w.value⟩,
    1+a.cost+1+1+1+2+r.cost+1+v.cost+1+u.cost+4+w.cost+3⟩

theorem image_spec (e : V ≃ Fin d) (Z : List (Slot V E)) :
    let b := image K e Z
    b.value = state Z ∧ b.cost ≤ 20*(1+Z.length)*priceAt Z.length d := by
  obtain ⟨r,k⟩ := tabulate_spec (.given _) _ (fun i => (rowAt_spec Z i).2)
  obtain ⟨s,v⟩ := tabulate_spec (.given _) _ (fun i => (swap_spec Z.length i).2)
  obtain ⟨a,c⟩ := fill_spec K e Z.length (Deck.reader Z) (List.finRange _)
  simp only [fun i => (rowAt_spec Z i).1] at r
  simp only [fun i => (swap_spec Z.length i).1] at s
  simp only [image,r,s,Seq.all_eq,a,Seq.pack_spec]
  refine ⟨rfl,?_⟩
  have := price_pos Z.length d
  rw [List.length_finRange] at c
  simp only [loopCost] at v k
  nlinarith
end FastLDMI.Blocking.Emit.Dir
