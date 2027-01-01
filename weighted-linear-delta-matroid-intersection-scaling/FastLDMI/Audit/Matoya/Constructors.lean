import FastLDMI.Audit.Matoya.Scalar

/-! # Paid constructors, using zero-based slots and ordinary single writes -/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

namespace Report
variable {L : ℕ}
def pair (a : Report K A) (b : Report K B) : Report K (A × B) :=
  ⟨(a.value,b.value),a.steps ++ b.steps ++ [.write 0,.write 1],a.peak+b.peak+2⟩

def seq (a : Report K A) (b : Report K B) : Report K B :=
  ⟨b.value,a.steps ++ .move :: b.steps,a.peak+b.peak+2⟩

def branch (a : Report K Bool) (b : Report K B) : Report K B :=
  ⟨b.value,a.steps ++ .branch :: b.steps,a.peak+3+b.peak⟩

def casesTag (a : Report K A) (b : Report K B) : Report K B :=
  ⟨b.value,a.steps ++ .branch :: .project :: b.steps,a.peak+3+b.peak⟩

def stop (n : ℕ) (b : B) : Report K B := ⟨b,[.test n n],0⟩

def write (j n : ℕ) (a : Report K B) (t : Report K Unit) : Report K Unit :=
  ⟨(),[.test j n,.move] ++ a.steps ++ [.write j,.advance j] ++ t.steps,
    a.peak+1+t.peak⟩

def tab (h : Report K ℕ) (v : I → B) (r : Report K Unit) : Report K (I → B) :=
  ⟨v,h.steps ++ .start :: r.steps,max h.peak 3+r.peak⟩

def next (j n : ℕ) (a t : Report K B) : Report K B :=
  ⟨t.value,.test j n :: (a.steps ++ [.move,.advance j] ++ t.steps),max a.peak t.peak⟩

def scan {W : Type} (h : Report K ℕ) (s : Layout K W B) (a b : Report K B) : Report K B :=
  ⟨b.value,a.steps ++ h.steps ++ .start :: b.steps,a.peak+max h.peak 5+2*s.words+b.peak⟩

theorem erase_pair (a : Report K A) (b : Report K B) :
    (pair a b).erase = .pair a.erase b.erase := by
  simp [pair,erase,Execution.pair,Step.event]

theorem erase_seq (a : Report K A) (b : Report K B) :
    (seq a b).erase = .seq a.erase b.erase := by
  simp [seq,erase,Execution.seq,Step.event]

theorem erase_branch (a : Report K Bool) (b : Report K B) :
    (branch a b).erase = .branch a.erase b.erase := by
  simp [branch,erase,Execution.branch,Step.event]

theorem erase_casesTag (a : Report K A) (b : Report K B) :
    (casesTag a b).erase = .casesTag a.erase b.erase := by
  simp [casesTag,erase,Execution.casesTag,Step.event]

theorem erase_write (j n : ℕ) (a : Report K B) (t : Report K Unit) :
    (write j n a t).erase = .write a.erase t.erase := by
  simp [write,erase,Execution.write,Step.event]

theorem erase_next (j n : ℕ) (a t : Report K B) :
    (next j n a t).erase = .next a.erase t.erase := by
  simp [next,erase,Execution.next,Step.event]

theorem erase_tab {h : Report K ℕ} {d : Axis I} {k : LoopBound d}
    (p : h.erase = k.evaluate) (v : I → B) (t : Report K Unit) :
    (tab h v t).erase = .tab k v t.erase := by
  simp [tab,erase,Execution.tab,← p,Step.event]

theorem erase_scan {W : Type} {h : Report K ℕ} {d : Axis I} {k : LoopBound d}
    (p : h.erase = k.evaluate) (s : Layout K W B) (a b : Report K B) :
    (scan h s a b).erase = .scan k s a.erase b.erase := by
  simp [scan,erase,Execution.scan,← p,Step.event]

end Report
end FastLDMI.Audit.Matoya
