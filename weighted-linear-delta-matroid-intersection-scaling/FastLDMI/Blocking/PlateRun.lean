import FastLDMI.Blocking.SeqPack
import FastLDMI.Blocking.ChipOps
import FastLDMI.Blocking.Plate

/-! Compile the slot list. Each width is read from the stored peak of
a packet. Exits are never searched for a matching field coefficient. -/
namespace FastLDMI.Blocking.Emit
open LDMI Forest MM
variable {V E U K : Type} [Field K] [DecidableEq K] {n : ℕ}

section
open Chip

def roleStart : Chip K V (Slot V E) := arg.pair src

def roleAt (b : Bool) : Chip K (V × ℕ) (Slot V E) :=
  fst.pair (if b then snd.leave empty else snd.enter)

def roleReal : Chip K (V × ℕ × E) (Slot V E) :=
  fst.pair ((snd.left.sub init.inc).leave snd.right.some)

def fetch (a : Axis V) : Chip K ((V → E) × V) E := fst.read a snd

end

theorem fetch_value (a : Axis V) (f : V → E) (c : V) :
    (fetch (K:=K) a).run (f,c) = ⟨f c,1+1+2+1+(1+1+1)⟩ := rfl

variable (K)
def beginList (ss : List V) : Result (List (Slot V E)) :=
  Seq.maps (roleStart (K:=K)).run ss

def stages (a : Axis V) (f : V → ℕ) (b : Bool) (c : V) : Result (List (Slot V E)) :=
  let k := (fetch (K:=K) a).run (f,c)
  let r := Seq.range k.value
  let v := Seq.maps (fun j => (roleAt (K:=K) b).run (c,j)) r.value
  ⟨v.value,2+k.cost+1+r.cost+1+v.cost⟩

def tokens (a : Axis V) (L : V → List (ℕ × E)) (c : V) :=
  let r := (fetch (K:=K) a).run (L,c)
  let v := Seq.maps (fun t => (roleReal (K:=K)).run (c,t)) r.value
  (⟨v.value,2+r.cost+1+v.cost⟩ : Result (List (Slot V E)))

def issue (a : Axis V) (ss bb : List V) (f : V → ℕ) (L : V → List (ℕ × E)) :=
  let p : Result (List (Slot V E)) := beginList K ss
  let x := Seq.stitch (stages K a f false) bb
  let y := Seq.stitch (stages K a f true) bb
  let z := Seq.stitch (tokens K a L) bb
  let u := Seq.join x.value p.value
  let v := Seq.join z.value y.value
  let h := Seq.join v.value u.value
  (⟨h.value,1+p.cost+4+x.cost+4+y.cost+3+z.cost+2+u.cost+2+v.cost+2+h.cost⟩ :
    Result (List (Slot V E)))

theorem begin_spec (ss : List V) :
    (beginList (E:=E) K ss).value = Deck.starts ss ∧
      (beginList (E:=E) K ss).cost ≤ 3+(9+4)*ss.length :=
  Seq.maps_le _ _ _ (fun _ => rfl) (fun _ => le_rfl)

theorem stage_spec (a : Axis V) (f : V → ℕ) (b : Bool) (c : V) :
    let r := stages (E:=E) K a f b c
    r.value = (if b then Deck.dummies f c else Deck.entry f c) ∧ r.cost ≤ 26+42*f c := by
  have h (j) : ((roleAt (K:=K) (E:=E) b).run (c,j)).cost ≤ 17 := by
    apply (Chip.cost ..).trans
    cases b <;> exact of_decide_eq_true rfl
  obtain ⟨k,t⟩ := Seq.range_spec (f c)
  obtain ⟨e,d⟩ := Seq.maps_le _ (List.range (f c))
    (fun j => (roleAt (K:=K) b).val (c,j)) (fun _ => rfl) h
  rw [List.length_range] at d
  simp only [stages,fetch_value,k,e]
  exact ⟨by cases b <;> rfl,by omega⟩

theorem tokens_spec (a : Axis V) (L : V → List (ℕ × E)) (c : V) :
    let r := tokens K a L c
    r.value = Deck.exits L c ∧ r.cost ≤ 14+49*(L c).length := by
  have h (j) : ((roleReal (K:=K) (E:=E)).run (c,j)).cost ≤ 40 := by
    apply (Chip.cost ..).trans
    simp only [roleReal,Chip.cap,Chip.pair,Chip.leave,Chip.fst,Chip.snd,
      Chip.sub,Chip.init,Chip.inc,Chip.some,Chip.left,Chip.right,Chip.op,Chip.via,
      Chip.atom,Wire.cap,Op.work]
    decide
  obtain ⟨e,d⟩ := Seq.maps_le _ (L c) (fun t => roleReal (K:=K) |>.val (c,t)) (fun _ => rfl) h
  simp only [tokens,fetch_value,e]
  exact ⟨rfl,by omega⟩

theorem issue_spec (a : Axis V) (ss bb : List V) (f : V → ℕ) (L : V → List (ℕ × E)) :
    let r := issue K a ss bb f L
    let Z := Deck.plate ss bb f L
    r.value = Z ∧ r.cost ≤ 150*(1+bb.length+Z.length) := by
  obtain ⟨p,w⟩ := begin_spec (E:=E) K ss
  obtain ⟨x,m⟩ := Seq.stitch_spec (stages K a f false) bb (Deck.entry (E:=E) f)
    (fun c => 26+42*f c) (fun c => (stage_spec K a f false c).1)
      (fun c _ => (stage_spec K a f false c).2)
  obtain ⟨y,l⟩ := Seq.stitch_spec (stages K a f true) bb (Deck.dummies (E:=E) f)
    (fun c => 26+42*f c) (fun c => (stage_spec K a f true c).1)
      (fun c _ => (stage_spec K a f true c).2)
  obtain ⟨z,v⟩ := Seq.stitch_spec (tokens K a L) bb (Deck.exits L)
    (fun c => 14+49*(L c).length) (fun c => (tokens_spec K a L c).1)
      (fun c _ => (tokens_spec K a L c).2)
  simp only [issue,p,x,y,z,Seq.join_eq,List.length_append]
  refine ⟨rfl,?_⟩
  simp only [Deck.plate_size,List.length_flatMap,Deck.entry,Deck.exits,Deck.dummies,
    Deck.starts,List.length_map,List.length_range,tally_add,tally_const,tally_mul] at m l v ⊢
  unfold tally at m l v
  have eq : (bb.map fun c => f c).sum = (bb.map f).sum := rfl
  omega
end FastLDMI.Blocking.Emit
