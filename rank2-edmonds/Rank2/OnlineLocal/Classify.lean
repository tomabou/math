import Rank2.OnlineLocal.PairIDs

/-! Incremental column labelling. If the rows are empty, the only
overhead is the explicitly charged ordinal traversal of the columns.
The square case absorbs that traversal using one cell per column. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Tagger
open Online Online.Numbered
variable {m n d : ℕ} {J : Type} [Fintype J] [Address J]

def start (d n : ℕ) (J : Type) : EC (Keys.start d n J) 2048 10 := by emit_ec

def prepare (d n : ℕ) (j : J) : EC (Keys.prepare d n j) 2048 17 := by emit_ec

def advance (e : Tagger d n) (j : J) : EC (Keys.advance e.labels.spec j) 2048 212 :=
  EC.pair .fst ((prepare d n j).seq e.gate)

omit [Address J] in
theorem advance_paid (e : Tagger d n) (hn : 0 < n) (j : J) :
    EC.Pays (Keys.advance e.labels.spec j) 1 := by
  unfold Keys.advance
  apply EC.Pays.right
  apply EC.Pays.first
  unfold Keys.prepare
  apply EC.Pays.right
  apply EC.Pays.right
  apply EC.Pays.right
  intro K _ _ t x
  have h := EC.Pays.tab (fun i : Fin n => (Code.addr (Keys.base i) : Code (Keys.Loop d n J) _))
    K t x
  rw [Fintype.card_fin] at h
  exact hn.trans_le h

variable [Numbered J] [InOrder J]

def classify (e : Tagger d n) (J : Type) [Fintype J] [Address J] [Numbered J] [InOrder J] :
    EC (Keys.classify e.labels.spec J) 2048 (size J*213+16) := by
  let r := EC.allOf (fun j : J => e.advance j)
  exact ((start d n J).seq (r.seq (.seq .snd .fst))).pad (by omega)

def square (e : Tagger d (2*m)) :
    EC (Keys.classify e.labels.spec (Line m)) 2261 16 := by
  by_cases hn : 0 < 2*m
  · let r := EC.allPaid (fun j : Line m => e.advance j) (fun _ => e.advance_paid hn _)
    exact ((start d (2*m) (Line m)).mono (d:=2261) (by decide) le_rfl).seq
      (r.seq (.seq .snd .fst))
  · exact (e.classify (Line m)).mono (by decide)
      (by rw [show size (Line m) = m*2 from rfl];omega)

def narrow (h : n ≤ d) : EC (Keys.narrow h) 2048 5 := by emit_ec

def shrink (e : Tagger d n) (h : n ≤ d) (p : ℕ) :
    EC (Keys.shrink h e.labels.spec (Fin p)) 2048 (p*213+24) :=
  ((EC.pair .fst (e.classify (Fin p))).seq (narrow h)).pad
    (by rw [show size (Fin p) = p from rfl];omega)

def compress (e : Tagger d (2*m)) (h : 2*m ≤ d) (p : ℕ) :
    EC (Keys.compress h e.labels.spec (Fin p)) 2048 (p*213+48) := by
  let r : EC (Keys.shrink h e.labels.spec (Fin p)) 2048 (p*213+24) := e.shrink h p
  unfold Keys.compress Keys.replace
  emit_ec [r]

end Rank2.OnlineLocal.Tagger
