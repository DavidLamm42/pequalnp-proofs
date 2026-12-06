import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27425.Chk

noncomputable section

def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩

end Trie

theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

def stop : Cont := fun _ _ _ _ _ _ => false

def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def fuelW : Nat := 1024

def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

section Soundness

variable (a : Nat → Bool)

def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    ·
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    ·
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h

          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end Soundness

theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w

def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words

def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks

end

end PEqualNP.Outside.L_lib_27425.Chk

namespace PEqualNP.Outside.L_lib_27425
open PEqualNP.Outside.L_lib_27425.Chk

def cnfC (k n : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range n).map (fun v => (List.range k).map (fun c => 2 * (k * v + c + 1))) ++
  E.flatMap (fun e => (List.range k).map (fun c => [2 * (k * e.1 + c + 1) + 1, 2 * (k * e.2 + c + 1) + 1]))

open Classical in
theorem col_sat (k n : ℕ) (hk : 0 < k) (E : List (ℕ × ℕ)) (col : ℕ → Fin k)
    (h : ∀ e ∈ E, col e.1 ≠ col e.2) : FormulaSat (cnfC k n E) := by
  let a : ℕ → Bool := fun x => decide (1 ≤ x ∧ ((col ((x - 1) / k)) : ℕ) = (x - 1) % k)
  have av : ∀ v c, c < k → (a (k * v + c + 1) = true ↔ ((col v) : ℕ) = c) := by
    intro v c hc
    have h1 : (k * v + c + 1 - 1) / k = v := by
      rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hc]; simp
    have h2 : (k * v + c + 1 - 1) % k = c := by
      rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    simp only [a, h1, h2, decide_eq_true_eq]; omega
  have lp : ∀ x, litVal a (2 * x) = a x := by
    intro x; unfold litVal; rw [show 2 * x / 2 = x by omega, show 2 * x % 2 = 0 by omega]; simp
  have ln : ∀ x, litVal a (2 * x + 1) = !a x := by
    intro x; unfold litVal; rw [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]
    cases a x <;> rfl
  refine ⟨a, ?_⟩
  intro cl hcl
  simp only [cnfC, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hcl
  rcases hcl with ⟨v, _, rfl⟩ | ⟨e, he, c, hc, rfl⟩
  · refine ⟨2 * (k * v + (col v : ℕ) + 1), List.mem_map.2 ⟨_, List.mem_range.2 (col v).isLt, rfl⟩, ?_⟩
    rw [lp, av _ _ (col v).isLt]
  · by_cases h1 : ((col e.1) : ℕ) = c
    · have h2 : ((col e.2) : ℕ) ≠ c := fun h2 => h e he (Fin.ext (h1.trans h2.symm))
      have hf : a (k * e.2 + c + 1) = false := by
        cases hh : a (k * e.2 + c + 1)
        · rfl
        · exact absurd ((av _ _ hc).1 hh) h2
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      rw [ln, hf]; rfl
    · have hf : a (k * e.1 + c + 1) = false := by
        cases hh : a (k * e.1 + c + 1)
        · rfl
        · exact absurd ((av _ _ hc).1 hh) h1
      refine ⟨_, List.mem_cons_self .., ?_⟩
      rw [ln, hf]; rfl

def E0 : List (ℕ × ℕ) := [(0, 11), (0, 25), (0, 32), (0, 33), (1, 4), (1, 9), (1, 21), (1, 24), (2, 4), (2, 10), (2, 12), (2, 21), (2, 31), (3, 6), (3, 19), (3, 20), (3, 22), (4, 19), (4, 20), (4, 22), (5, 26), (5, 27), (5, 28), (6, 7), (6, 11), (6, 18), (6, 30), (7, 8), (7, 28), (8, 11), (8, 18), (8, 25), (9, 27), (9, 28), (10, 14), (10, 19), (10, 23), (11, 13), (11, 15), (12, 26), (12, 30), (12, 31), (13, 17), (13, 18), (13, 26), (13, 29), (14, 28), (14, 31), (15, 26), (15, 27), (15, 32), (16, 28), (16, 29), (16, 34), (17, 26), (17, 28), (17, 29), (18, 20), (19, 34), (20, 29), (20, 34), (21, 27), (21, 32), (22, 24), (22, 30), (23, 28), (23, 34), (24, 28), (25, 28), (28, 30), (28, 33), (31, 32), (31, 33)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254]

def words : List ℕ := [
  0x15dc194ab622a54b90207c0d3eff5cbcd2aed35b24b2ae1da1d581c60bf55ef7038b82a4d0d9587e8c0033560aa3a9ba009e5e07c940c5f9209a4208008270545b949e9d0030176a44a0e8340e8306d4edb54a1504151e02502351c8c81001068e92c1849b810c164497416300e0110a460f8f400a44a228741a09c14123d428e464a80d82002a53102c60200287008a75b894c21f1e834745e07a8834120125830615da8532112124dc0c610130188683b0df04b4f2f03ebf8113d3aba0f2de10c51501000514909cd6031191016498311e0a152686cac3f4608ccc2f3c0ed0e5957255da9b782e5e60f8180180ad4f1d4dc5c03408864e06048044d4f84490be0faf60e877192d3600623016e9e37170b0501f098341407420962803058062b38064aa72092282c7152a24ba520687008555487c7aa20d04804a15a0447e5e0790014615d90d16c6101681cc37c15d6000622f53c8637170b0501f09834140741c0c27388a496b60f05806bb72864aa8a0b21dc0920c25c740c00a24ba0b18024641c020e0121f1e8f50a12012a0361121294c44c060800a4b4f13d342530af03ea20d2fdfca75ba85685e079852e2b368549a1b2b08ccc3b43a55dab97980180ad4f1d4b84907418e2b60f0980cbb4e8acd44e060c00e4b4f0b4e8bc0f8c810bf7c93532374131040a00d27032c75da8d6ac314a644c6007808005f4b0d4f629360144800602e13c9a2e11c5c068280006290289184202340d8ebb3003cbb0043b8c4e7129aa16c1e50069769d51a689c0c2fbf98af926a7d7c1f5e91d0244259042a4d0d95972f3003015a9e3a9b81e0681a086c084e06466744c898580701000626a1a9ec0a24154008d0142b7d8c2061ae54ab6179e076874dbc18af9002fd6ead3a9740d006fb18408480b0d725c0798606535420488a00d03804a34d04c864e0621dc64b4d89ce2b60f2ee045f7f1353e11243145447122f83e04002f5f603160549a1b2b2e5e60064b015a9e3a9b80d040da9db6a541a082a3804a146e3d1a03002091c02c60920c07008977107cbc8a0b224a81601864982a030a4de70091cd4c5406945244405aa570494b8ed0e95768015a86401b8c25223098341481848e6a6389bca80d14018a6a828a484e6b50068880b51ad492973003cbb0142918240207904940c27a745673089209a9f2fbf83656002fd76ad4f1d4dc46810c03804053f83e3d5d07824025ba6c1e41250309e9a510694eb750ad172f3089209a9f002fd5a9e2f869fc1b53b6d5285410547809408d47232040041a3a4b06126e043059125d058c038040f8f4240207904940c45b949e9d5d0796f00159b4900b52ad88a950d95876874abb572f3089209a9f002fd5a843a9748d01190e01208008f50a0d18aa0361e0229db60b1b074ba820aa202c812222caa0e0106006132185c964e060a00c877192d3627388549a1b2b044904d4f8017eb752210ea3a1540156b20e9481ab566955466c089a58a5153801609f353fc020919034743804a58303d42a4dc0a80da182ca531224ba200287008253087c7aa20d048049f4c03c824a0622dca4f4e88ccc3b43a55da11241353e005faed5aa65006814fe,
  0x14b18078300d0521c091da1072325306c100154b701a3742055024407008223c0e0103f0f0033184a4410f03412050121e41250301c0227a8026496007d7f115ec40223c0e0103f0f05c380a2444c0c8c0b14c1c92942a034a2a161ae48a9552988d0112e03c400535b18beb429aa09a991198000cc5d2852c6e3618078240d0522400018b00e2b640858c2065bf18af90033184bf02444864e06048044b4f03c8e005e930211010b2df8c9162f83e0200305f40715af48ec61003804c56f0448a820aa15b8a80da9d083a04a046a391902002131e834620066309483c0f828090f0b21dc08b2f248301e02254721d180012c880d02e1c1643b81165e490603c044a8e43a30050041b0444c0c12321c02476845306d4a6214c1c400529aa09a9911981401a63aed52b851ad49297002e93c963718478240d052089e5e07c940c609249e435fbe4240262080223c61b741e440e011010d0f8c400c654130741a06c100c27388ac98b60f06006b97205ca8005d224501481ab1681d2a03566cc29a88d4ff28a9c00b04fc0802091c02c60920c07008977107cbc8a0b21dc6b60f2ece60d86a24a81601864982a030a60e53542803427842a570a35a8cd006007a6032816e97dfc9d141244ac2812f83e0682306165d81af5f60316320429f7fb2decb979a6de095769ad923b438bcf023330549a1b2b00198b0569d4dcfe0da9db6a541a082a3804a146e3d1a00150801d0361a06139c4524b5b0782c035db943255450590ee04497524180e0112e3a0f8c41801058d8123241054700942b707a855406d4a62100144a61510694eb750ad0bc0f30a5c566d2402c8b0c40b758420628a88e24020000f0b63be89ea000305709e4d250dc5c1d0b8441a0a00a161643b81125d4906038044b8e83e31060041636048c904151c0250adc1ea15501b53add4a622f03c400530ad44a615106942a829034aaa645954e4120c00ce26f0b92c500615c28a292139ac00b84f251006e2e1388a3a11068290c0b21dc0892ea48301c0225c741f18830020b1b02464820a8e012816ea15b83d42b0840a80db1574a75ba94c45e078800a615a894c2a20d22caaa15406006528385c9628030ae14514911016478489e103340260329d141244a4f5031df40060ae13c9a4a1b8b83a17088341403c2c34a14ca8d524c061501a4b4d94d4ab60f1c024bb399cce0005c278dc50270ae140c26a64969b500696c1e51ad576733003c54062fa58526c002e13c5c2711c4d09040d4f6373b118163003914d62d3400090321709e100d2aa98a29239048880b389bc8e6c001b8a44814c1c6e0c00a102a091c02c608122248301c0203804977107cbc11212282c4c0621dc64b4da24a8b60f05806bb39864982a0309cd0836f0b00e313b0d81033400d4f62936260324605a7450491281800051531040c77d13d401324b0204c35c9152a152686cac2f3c255da9b782e5e6031600192ad4f1d4dc5d818818af9638ad7c1f034117afb0032584c056a78ea6e8124ca40d2302ca2a1249b4d01115018dac72aaa4524b510682c0350a6432552603115052790c2402088fc800a21a2cb40e2bac1781f5fc00969b139c56c1e,
  0x10d83a4200018a40e2561080900b62ae88e962f03cbab65206d52851e0247633050040a2d068e94e63650852c181101592f549bb0728610995541c56b24d41134a84a00d29c7d9afd63be9801f5ea78940c5f92106452690800ae4a1b0c0542711048110448036a96e29d6e840a9781e816e97572c21031454040000c58a531320422002b2dec23332b038ab6401c4a6808920166b5111d2600663195c8236180a6441247c04112104c804c06108144b4d8fd1eb60f2302eb979a3dceac0e2ad9068089ad445206945486e092ece673380015c90381b0a84e200ac1d1e0aa0c8a851b840040c0083c76091786a381324b003ebf8d9051a7609a1ca67526850061d2d05ca219261f0282a031ed9c273702d066e8aa9d6e474b1781ebd7c205ba5d5c80c52c28d275e2977716d5e3d440c4f279699fdb24f4d15552615a801a6af518a234164597913130f010009643070340a8e104940c074749a9f002fcb44e2046c40c55d31c565e07818005d4a80c46440591d265206945486e091cce049368a80c2738ad83c0516ae538ca1093018c97d92d3cbc0fafe3ac18e1c59e7c0a21cb87b2c83c761a8d9051a1d2b85c9c76099d63479699fdb24f4d15552615a96d5ebb7a335ee0069b095ea314468143f4490c80560704804595884490005f968800e8e834a2a429a4cdc122302ce670249b454061392828030c955141644b91701e22a556e9b2e03c940c2fae89a4262080200263be8264927a68aaa930ad400c260ae94686380a02c0e8e034a69328a908c0b370488a9538b3ce670249b4b80f3e05054062fae8f6501392988200a4398efa6046c3c042aaa4c2b5189e47a884bbb93af15dbd19af7003095ea33f0a0381a0b46c7c0e010fa321121130184b4dad83cb9722202c8729852364f4d16d5ebb7a04c7a8b2f00184c057a8c501f0b46c3ebf88af53c051212818468c135386f372e03c26032ddc62b262182c1801a26064f4d15552313ca75e2bb7a335ee00613015ea3450a02c148d850fa5a3db383804374603e3d2389024020244422485f07d7a9e07904940c26c65830e1fa3036560a9349e9a2aaa4c2b5189e47a882dabd2eee4ebc576f466bdc00c257a8cfc751446814414510c80580704804575803c8ebc0fafd3e1121001805a268fa320c26a70969e5c079781f5b9c57efc130199421159b5922c2402c051522c5000cc602e9386e2a1388c301446004131e83c8e1e022f03e1d2eafd3e11212202c4c0621dc64b4da2caab60f06006b93905c9600602e89c290d0522e1643b8d16555b07830035c9c82e4b14455131305a0d4eb723a58bc0f40b74bab9018a400c35d2712c6e3015078300d0522c081a9d466801701d3019169a136271301808001b9f0566d03894900b22c50009c371508c301400a2a1238a94e67029034540628a484e6b001b8a8451445002091c03462920c078089570874ba004b224340a89a48880b28428926d002e13c6e27118570a0daa5b8a541a102a3804a0c6c3b198014c801e02d06194da0532261a02004001b9f00e25199d0900b1601c8e6c179a4510344438150f52ad88a952e03d06de2fae80a2a62080264963be800cc61305749c,
  0x1260e85c270d4905aca1081242cd7eb1df4c08f105208e0ba2caac97aa4dd88d7315d5a394306006aa0e2bd941d2d05ca2ad5e9b0227c0a190206b51054947b6a18d7e52068980cb0811a58a515392d302b36a78344805b1574a75ba8568474b19d887f6ca45d6a38d1162800699b8be54144781c595896d16be0f90814bd238fc7c0e8f001a6c4602b94c92451b8ac4a200e0501c0a479be840ab1840816d30df0a40daf03ea991afc908322840040d1884e441e0206e3c0069b1180ae53249146e250e0501c0a03a3cda40055481b429195323090090636089081401260301a3a27a752c185d40d2ae1440590e5c048bc00a64922894381406c280e8f3e1781f610817e48638ac2002030001e3b0289c34044d0643e5e60a8026434ea091416270306c0844b909a9c1a9d5701e1701d6ef24cbbc5a77550715abd320415eca62ae8c6bf36044bc0f4394d60ff34b1496982ea5406230a00d3c1a2202c3a5a0b94542a835a888e935d9cc926d189a8324c3e050a40d15018f6ce28a90667d139b8cec43fb65471a0034cde602a0a1fe01048c816831c0247a855406d4a62100154eb71da1c46662f03d581c2ea5556f22202d6c1e23a4d7673249b4a40d15018a2a4139b8dd25068c43c040ec91801f5fa7d729c260317a474091096410d8ec1d1e57c68dac730ad4aaa927a684a610034d46288d17d3d0b100152aed1da1c5e7811999581c0a92956f5130199021018a4566d658b5362761080900b024858aba23a58bc0f2ec7c8b1463be99afd0030570ae401b8d8602a0a0481a92871566556b24400535044466334a854c1b2803552dc29c7d081541b79882061ae54ab6003318cae401b0c05d2a110491f87a0dbc3d42b1040a80db0d72a55b1701e5f908145aa731b28422202b25ea2132aa838ad7f11628b16a1bd9c7a0a1d0267d2d1dcae0b181e5a67f6c894c255549856aaf8d06c761324b1df4cd7eb003ebf4f930184b2093d34bd2383a3c0069a8c501d9200006290389584202402d8aba23a5800c62f91009210a1f4b47b67070086e9107c7a12010463c2a0309e481b909fdb29175894c24f4d15552615a9b58eaf8d001a6a31403a3c1b5398d4ab654c8c44052e03c728610994be96550708c0b56bcc8a925c078a00d5ba6ca6a5068c4940c384783c04419149a42208fc3a3c249b57673002b9206c301509c2b12068220e8f00006290389584202402d8aba23a58bc0f2ead9481b54c8c0a2d5398d94211101592f51ca184265550715ac935044d2a128034a71f66bf58efa6007d7a9e068c4940c0f0117e48419149a420e8f0200209c88de6e229ac00d3571b0c0542709c481a0749002091a82c66800a8e812856e0f50a0054a08700c91bf99b005607156e64605d1e902002962d41fa30f4143a04cfa5a3b95c3804219003e3d3cb4cfed948bac00d3571b834139106d4ada54a1500151e02506361d8cc1401068e94e634b060440549bb0728610995541c56b9d1c1746a3c7c0a4291886400900823204ab851016459543003229ac2a4a13018571e38b3c828d0b938f8143b04d0e5c3d964ea56048bcf2d33fb6522eb129849e9a2aaa4c2b536b1d5f1a0034d4628,
  0x1412282c4e060d810897213538353aae03c2e03adde49977a4dd839430b4eeaa0e2bdee071733252c19283c76091786a2441469d8265d5992d30212fa1ca67526a78341401a858cbb398c4d419261a8222a031a596333e89cdcb00e9b824b36a9c59e1d2d05ca27c0a1ee08ad8f2d55873531b546494a151fea38d19d8879699fdb200698a1fe84534987409428dc7a340600416394a06189274bb89781f450597efc44b9194215c07992f55bbc926ec1ca19541c57ca000cc602e958862e12080200702252da4020d481b0500552dc068dd09266249d781f5398d7f1d11014b6af1ea204a670033180af2e12080200702250962f03c8c0b30aec8a2363080052461be000cc622f4b8489386d4ada54ae100153003d06de2fae800c553210b9262113018100113d401324801824a0749400051681c56ca10b1840c97db0df000663117a02920b40800650840e2b0188d92fb63080880b5e07d8aba23a5982a02f03c9c0c30ae09a425406d7f1d0800986dd52b681e444020d4e6305470440566bdd2eee2dabc7a881299d5c1c55bc96c1e5cb91101645978263d0f01000ba56218b84a24100401c0d44a086089335eebb7a25ddc3d44094ceae0e2ad78620819580a00d2c83a9f812c5a86f6706cb2152800168ac511ecd8668240198fe3a04cee4e0b00c324c150184f1e37b3836590a940f41426a64fad550069641d4fb1562bf55af0d0113104196f65cbcd36f035b24cabd179e0cec43cb4cfed951c68929436a8d6aac2a3fc00d3568a23cfd6007d98215f921922c0800804005ea781e41038a0940c09c89381927a740a24579e532805d0788c0b1801c65085b9c48a6b169a000d3652e1346e261205c270d479fac00fb3042bf2432458100100800bd4f03c820714128189c0c93d3a99402e83c328432decb979a6de02f3c04e44ac0e06cb2ab5e1e82862081f5aa65602c83ab566abd946c089ad8c4d4ca8034b15527d4e69509401a5349814484605adce26f37114d626030ae3ca95c1252e607f99d887f6ca8e34006995050ff0da95b4a7422002a3a04a146e3d1a20c8a0c00840040b1c83c760917a50301a0225dc41f2f04c868a0b13818897213538b80f2dde493760e50caa0e2bd946c089a58a4b4c27834a1541ad4452069454887299b82414019c59e1d2d05ca27c0a1ee48ad8f2ece673380649867621fdb20069aa14454240ae3c1032b00c6bc59075541c5ab355eca36044d2a135b18a00d50068a6a54fc08e01258b50dece002b1447b39198a9247f3345c740981800772700c4c1601a60321528275047a0a0d8107d678d4f605121c02446059bd4845491401a5354280349f812c57e333a188202c03a6de0655e8bcf067621e5a67f6c8649831351cce00069ab54454240ae3d00663f8e8133b9382c030c930540613c9196f65cbcd36f04abb47687179e1581c0d9642a5055af0f41431040fad532b01641d5ab355eca3604562aa34a84a00d35b18a6a826a65401a61ae54ab64faccb80f2fc78deff33b10f2d33fb65471a0034cc054143fd00980c8ca109d141244a060000c58051532042c410335fac77d3020c0f20928184f4eae83cb73880194c25c2913494,
  0x137a7e3c4b96aae54440591cd82f348a1fe4996001a6cc5697260d53e051641d3db396aac3741ca80d3fb64a2922202c8e6c143fc00d358148912f219381812011353e11242f83ec192801784a074b9aa7c0a2c83a7b672d5586e839501a535428034a35a9801e5f95ac57e62081957aac0e2bde8ba0f2f53cb74d83c8267621fdb2b93927e3c51491101647360a1fe0069aa8b84b244b4c22495a8834c55d29d6ea15a27e3c4f4e801a6bc5dab4be0e95be9801f634857efc028b5942122ca992f5550715b2b57bd1741e5ea796e9b07904951327a684a61510698aba53add42b42f03cc2972aa506e7c179a57272143fd3f1e0034d985c24cb040c36eb1df4800ab003e8322afe36100116d1613201081441469d826752b06a0a856e2a0363f47a94c48c0b8800a9576a3dce3b4388ccc7969a45d60069b1178bb56a989c24074ac2a816ea0c8ac21004004c77d04e0ac08322dca00622ed4894420e8340e82b38dcfe3d050e8133e968ee570e0103e31060041683048c902440d8ec7009074947a856007d501b5ebed62bf52989902131040400565bd8cabd1da1c4666564ad5f135fa7c980c33b10f2d33fb654eb762ae84a6127a69441a50ad13f1e0034d985f2a1286d13018549a192a9d0268a0b1dcae8989872380b41a04881b1d83a4ac00faf6480313260329b408d01087718cce8b60f0b00ebb7a275e297770f510313c9e5a617258bcd2b9390a1fe0069b3188be57a9894368986d4ada54c8d0015418d81401068e92c184ab85101643970122f0d48824020791d781f60be90adf37a918d21280340a2d45b94a6a265085741e350448b2a64bd56ef249bb0d2c81ca19541c179a57272143fd4eb736b1d441a50ad13f1e089097e9f0034d98ae5617ca84d9586d4ada54c8d0015418d81401068e92c184ab85101643970122f0d0103e3d090081e475e07d82fa42b7c224263484980c5fbf00a2d45b949e9d65085741e22ca992f55bbc926ec1ca19541c57b28d81135a88bc0f29034c2972aa50912b53c799b1a0e9695abd3e050c8103db50c6bf58408d2c52eacca2a725a60425f33b10fed9179a57272143fc00d34fc78880e0120106111f84c7a0a8e102241e0206e568771ad83cbb7a25ddc3d442b838ab951101679698bcd247362e4e4a78f336341d2d1f0287b6a1fdb24b4c2b57a640818d7eb08119d885d59884be287f801a69f244ad1a40949d826c1929d4ac0f1d8245e00662e958863c17094481006e56194e8a13681030006808028b46e7665084600764bd532ef169dc0623199e800cc559145d2a0ca74509b408180034040145a373b3284230038ccf40311b25ea99778b4ee4405aa838494babcce60078900a5f5b88cc62f3491cd800662b14e5c148823c00028a8062362080880b63aec92973003cbeb75306d4ada54c8d0015418d81401068e92c184ab85101643970122f0d0110a460f8f4240261be01e475e07d7e9f08908980c45b949e9d5d0796ef249bb072865507182fd57bdc0e2e239b1727200335585c250a4391a5c2a0366007a95b4a74217d2c800a8e8124605a146e3d1a114460c00808000b1ca0c8a0513a5030100126832977104c869d,
  0x10d0103a573b04cea8c1f02882904705d26ec46b9872865540516e54291886400f8f5741e090096e9b07904940c27b10bad962be49a9f089217c1f3cb4d22eb5c9c850ff60bf5987f0034d78d90797e56614bab0384896abdee0f20ae83cb74d928184f62175b24d4faf83ec17eb30feb9390a1fe0069af155015f98820b0979957a494bab0386007aade45f5a14d50b60f28034bb4ea8d3467622e4e4287fa7e3caf7bb30fe00699709ec418830021e02024641d2b8e01276098f50a75808ed0ea80dab038a76d82c6cab792082ab60f204881b1daed3a0e97138184b6ca15bec61030d72a55b1e5a647362e4e4287fabdee4d4fb15f2be0fb05facc3f801a6bc2eb641a515514d50b00ea8034b566a8d8e6c089ae3ab3601902093761a590635e0e50c2132aa838ad6ca2dca43202e83c12012dd360f2099d88b93927e3caf7bb30fe11241552848059152a47360a1fe0069afcba4b6c8041633068e874094b0607a854ab85501b440594e6343970122f11014352212984dea451068a00d50b18a6a24fc795ef7661fd4ab62aa50900b22a548e6c143fc00d349228d65d1c080271d051051a3f479d8268c0b9d6028f739e5a6917591cd8287fa15bec61030d72c57c801a6bf5697484d945908145a8e9051a0f209d8264a061d6024d4faf83ec17d215bec6103145404002f5f603160fd1ec810a302ecb7b23dceac0e2ad9068089ad44520694640af899b58e4f4d28834a16c95528373e01c4a4805b0d72454a970fe7969a45d647360a1fe9f8f001a6cc3f8612ae14b8e91016060050e5c048bc352209008224226030969e0791d781f60c8016331d0247a855406d7efc028b516e55398d94215d078440564bd56ef249bb0728610995541c56b24d41137a90d2a15c9c94ab62aa50c29712984dac757c4c9e9a5106942d94fc786e7c03894900b22a548e6c61ae4b87f143fc00d36614640e14405929204397020020d43c1e44048d506de4047d882063be8264922a554ab661ae400cc60ab9146c30174a84e1e0901404903e9801f630817b24628a808000189930195fa7d368126030680825a6c66745b07858075dbd13af1189e45e695c9c800cc612bc9c361481a26091ea1472325406c100153b6c1636410550244074757c1f60be90adf63080b68b068c58a2a210283c0402000828d0e95d7afb018b07e8f3b04d90214605ceafe65bd91ee71da1d581c0d96556bc3d050c4103eb54cac0590756acd57b28d81158aa8dea434a84a00d35b18a6a833b10f2d33fb6522eb52ad986b903894aa942402c8a952e1fc8e6c143fc00d366285b2cb34045612f35b18a6a850069467f36b295c1c56cc1572a2202c932c179a48e6c143fd3f1e0034d985c3f968391c3e05016833db3902440d8ecdc12074b8e67f5ec9c6d1362ae94eb72f03cc2b52aaa4fed9389bc972d1ea212eee43b8d6c1e5dbd15c1c56cc1572a2202c932c239b05e695c9c850ff0034d98a32e1fc081d2d07c627c0a0300209191ed9c0b418e0126e090f50a733faa0363689a9d6ea5311781e20029856a5554894c2a20d285505297a04881b1d83a5cbd7dac57ec81098820cb7b1957a3b4388ccc67621fdb271,
  0x156a35cc9977adde4c97ab4c8000559d4f4194ea0936271b0200800199e80623002608a340309c04131e83c881e022002a1d1820db60a6229836a9320900a856f88cc0c61028034c35ca7d6621328e50c1b2b28da6b56099820656198d786964315f2be0faf6204d4e2e03cbb80adde4111fb05645a0716514400510d22900ba3dd4d01133da28d730fd185756b4c800055a90ea5d8e8550adf41b6d8c205306d86b952ad8b91a409101cff54b6442653eb6146d35ab04cc1032b0cc6bc34b218af9038b9982165bf17c1f5ec409a9c5c07977015bbc8223f60ac8b40e2ca28800a21a45201747ba9a02267b451ae61fa30aead64bd5a640002acea277fb40e4123f050e2a53db50a40d58408a2a74f06942b42f03cc2972aa50900b23c148a6b379b800c4511f0b8270346840c75db0c526007808005f4b0144800621708e0682a7d7c1f260317a47259041cff130189e9d159cd82b22d038b28a2002886914805d1eea680899ed146b987e8c2bab4527f6990000bb559d60200018a40a24610808c0b63aec92973003cbab6523100e2e6608596fc62be57c1f5ec40beb426a65401a4fbac16300e0110a460f8f424021ca1992f50d958223f60ac8b40e2ca28800a21a45201747ba91ae61fa30aead229ad52d951b4d6ac133040cac331af0d2c83eb61a02267b4442656990000ab3a89c1cff420e812a60d8f5880054291083805311883c04a95b43b422002aa69320dbcc41031d76600797d2c460592528540694d4a70091cda07e0a30df07b6a2f25cb08117566515392d3045359bcdc004fa10f8381383814eb529481a7009155287368120167e0a11d2c7b6a1781eb081175665153a7834a1300880a615c094c845359bcdc0054a88f8271036554b00e9401ab36614d446a089b58e555480168a33434c2a836da046aa60d82002a9428346800522107a0a620041235058e41a344005529061e0250a4641b6c7684090094c1b52ad81e4154990b80f2503048052fad09a9911981401a51b1cc29736044910735b30a6ab590753f0258b50dece3d0509e9d3f949741e0c00d72720b92c42651ca18d2c85bbc82a4d0d958fad85ab04cc1032b0cc6bc088fd82b22d038b28a2002886914805d1eea680899ed146b987e8c2bab5a640002acea293f844dac735c75441a09009429908908980c45b949e9d5d0796ef249bb0d2c81ca184265550715ac42e100969e0791d78d957bdd987f4fc797272143fc00d32041975170d9582a4d2790ce81309008ee8d088fc800a1fa3c868b4605cb40e4abb51ee72cab876873cb4d22eb143fd82fd661fc1e472bac178d952ad8b8400034d5ac482aea2e1b2b0549a74099dd1a40050fd1ea5312302e2002a55da8f738ed0e23332b038ab80b15745e079856a2530a148c4320288341201285321121130184f621e5a691758a1fe9f8f2bdeec17eb30fe0f2392d3cbc6c801a65c2004cea8c3b95c7c0a0e4688290569991c17110151ae610994f2d348bac50ff661fc86400900822420791c4a61510694299260309ec425a7978d94fc7800d355972020f30aecbeb7630814c1b61b754ada54c8d0015418d81401068e92c184ab85101643970122f,
  0x154918551d91a0dbca8903123ac0212cdaa7c0a1fcb6131e834621e0206e3c4f4eae83cb9390e50cb779074ae7b6bb3844d16911cfe2b7fb4c800055a00ee298f279781f250317e4826908200207a7c00c027048841d5ab3562aa36044a00d35b18a6a85006946611201446635306d4ab64faccb80f30a5caa942402cbeba22c05891d66bf4426534b2000c1592ad504615480287d6a9fda0b20e9c824b566ac5546f521b02250069ad8c535428034a3308900a2331a9836a55b1701e614b95528480597d744580b123acd7eb003ebd4f27d304a062fc904d210400413232a50a840a8f012831b0ec660a7083c7621328e50c696424dd87b6bb3844d16911cfe8b2a8adfe17271c4de4f4eae83cb9392dde4d32000156803b8a4371e030a4e427252e03c1401aedca192a8016c8b15058aa2503000900b028b4062922c059421610819afd63be992f50031182ab230aa3a952202cb8ff249b48e7f002ad007715bfdc28b7286808ba0f07c7ab94e048044c8803c8e93762dde40b1b0448a005eaad061c239a45006174a84e6b003315645154048a820a84004851b84c920c00b02520b1c83c760917a50301a0225dc41f2f2282ccd17225c80613ab4f0353aa1ca6b80f110162e0385006bb39924da31350649821328b4ee9376265deb77905c9c1d2b9051a473f80156803b97056ff010448a1324a082ac094a05b4cd17290360682aa570c5931801e5d3fa9d083a04a146e3d1a030020b1c83c760917a50301a0225dc41f2f2282c89722b4f08729ae03c2e0385006bb39924da3135064982a0309dfe5f4b0a4d821328b4ee394324dd8b77905c9c1d2b9051a00559dc8e7f3fa956c9f5994d26851b830020b1ca5030977124dd80917868081f2f2282c89722e03cbb39adde487298500619260a80c277f8a4d81727074ae00559dcba473fb84350f058cd06de1d02588201ea159afd63be826495406d80ff61ae54ab65398cb80f11014c2b512985441a50b18d41136b35681d58aa93ea728034aaa63904966d538b3cf81445954fe520c00cde6e0a92842651ca18d2c849bb02e4e3db5d9c2268b480a2429a4cbe966990000ab3b91c4eff0082c720917a50301a0225dc41f2f2282c897221ca60d1bae03c1401a10febb39864982a0309dcc93762dde41727074ae293614d2600602ad489e3b91dfe45080090523098f41a310f01036e107a7c16331d0247a855406d4e63110149e9a12985441a50b18d41136b35681d58aa8a00d2aa98e41259b54e2cf3e05116553f9483003379b82a4a10994728634b2126ec0b9383a573db5d9c2268b49a6400030156a44f1dca427730612ae14b8e91016060050e5c048bc00924506c14e14faf83e4c062f48e4b20801804e07a7d9e70091f0286f521fdac5006ad1a65554a8834a1300880a25322a1880b1ca503097712282c897221ca6b80f05006bb399cce01926084ca39431a59093762dde417271edaece11345a4d32000156a44f210ee52159fe3aa55b1720a46059144e353a8b80e49368c4d42a0309dfe071733042cb7e315f2be0faf6204d4e2e03cbb808a4fec1591681c59450447e400510d22900ba3dd4d01133da23f460b4ee57,
  0x177adde4c97a80180ab228ac2123349eca07d2d050061c0207cb0192786dc27809a2caa778f05c96280324dd8b7791d4f40055a005426054884e353a910162e03924da31350a80c278d01c5c5d5cb3042c21032df8c57caf83e478eaf6204d4e0a4e4111e2e03c1c022ed3a1b17938840800b1dbea96e04c8c0d1b8b4ee9977adde4c97a87cb67e0a1ee4000602ad44853e02a42df6308108c462be586b952ad97c1f2e03d822d30a5c566d2402c8f1d5ec40223c058c03804549903e5822a4848053c04ca0eb2fad09a9911980eed250069a0224fc099ed758b50365910994728634b20ea7a6990000ab511ee40df6308108c461ae54ab62e4140e2e6608596fc62be57c1f60a809c0c259041c0209c74728664bd57b10002ad504c23840151d17330420682b2df8c57c9756cbe0fa9188c124a148c3943325ea005e2ad50470982a3a2267b5da2c33d050c8103fb58cec16990000b53e18998b62e41548c42302d526422a484805038b8a0eb1198198215006996fc62be53e985f07c952e609257b10090082281428dc1801058e5281851b4d2ee25ab5914163f0510e5c3d9641e3b048bc42651ca18d2c849bb192f5249b49a9c44b91701e5d9cd6ef2002acf82b0da044e440581c5c474b332525e07b064a5d5992d309e0d284c022029857025322a188a56d2002a83229047e21328e50c9977924da353aab4f02e038c4d42d3ba146e0c0082c72940c25dc48a0b225c8b80f2ece6b77924dd80055a890c2b08838108129a182c1401a24ba1929070087e0a06c688b2aadde400559f0f42a0f058d200028a8062362080880b63aec92973003cbab34f06942eb2fadd4c1b61b754ada038a100154e0650a464da0424421a0209e9d1b9d9741e1801d7272239b05e6914019063628a90667d139b81401374895285068d078091db3146d35ab58fc143d964122f169dc728634b2126ec4cbbd6ef2608b400ab3e0a83634519b02254069ad8c53540014268283adf8ca10af83ecd172f5f0068d30840c75db164c600797d685d5b28034a40da7dd6a96c8980c2925858aa851ba29c20c00a9d080b19884ca394324dd8b779325eac1168245e0f1da8da6b56b1f8287b2c9a59000559f0762a0db3188a96ca95b40b19a8da6800a8e812b56b2146e3d1a1f8280c911ecb21a0220c8a1d1e040040f1f1f4a23e0505806434707cb019279bcdc15251e02626031dcfe29361185a41451601c5b5904c9221328e50c57569a59093761d4f40060aac542d1133daed1691e82876099fcb6792c078081b9107478100103c824a0613532a00d03468a3639bd483c049b02250068ed087d6a9ad985355a9836b2902a63aa55b27d665c079852e554a1201639431a59093761d4f4132493d405f90916020516b2842cd7eb25eac77d34c800060aac8c2a1680c2a4a0b9504c0644058526f45b88e0124b060e6d00c9492a393f050140143970f659048bc00923e1b8541b06488a27c0a058aa7f6b229c27b2cad1a61a87a88340b19a84c03a048880a3d42894c821328e50c696424dd8b77904c92836f3123ac314808000712a7d66a55b1701e614b920165f90916020516b2842cd7eb25eac77d00182ab,
  0x18e9c024a9321bd482402941d6233028034a31587cb0780993538773f94d26b80f11816bb399cce049368a86221329a590b7791d4f4454aa7d6600559741475091c59e6f521f1985006ad1a6555498d78696400156a3391485602089141e4141054940c40b749ea0099258420604898e2b42b700c275406c880b62ae94eb723a58bc0f30b109a9c1a9d5701e1701d7673189a8543105b6492ad169dd32ef5bbc800ab521704e0c27a809641604841c023e968223c0e0103e583c04ceeff408d4362f040042646068dd08c454ae146b51ca18ea7a26a71701e5d9cc54315bbc800ab5218414c4099e4b0772707808160186cb81529a182c89722e03cbb39864982a6cb1d76600797d6ea60da2dc4a942a58303c04a5472831b0ec661d180e50c93762dde4753d1255a0055a90b80b6c8a80800620800e2e61b7599010188d00152202d0a46239b02442140189e9d13929741e0a00d72e40b94510163e0d10e5c0d0103e580c93cf0133b9a5822d5bbc8ea7a00319568a41120541c6ca15501b1e0254eb71d8ccbc0f050c4c297159b47286002ad485c24ab56e5e07a98365d34a95c2a9428f012831b0ec660a189852e2b26120161801914d61525099b2473f9051a17270e50c575680180ab3b9a5f0bc0fb0840bf7e31dbe132331574840a9781e816d1756c006029504602b101c20614c7856ff40b6948d9003015677133645ccc948184ead3c0d4ea872983c88091a910162e0385006807faece649368c4d419260a9b25d34884ca2d3ba65de17271051a473f80180ab521dc4cd90001c5c0515332020311b10404405b1d76494b9801e5f5ba9836a942b0dba3c04a023c3b198a00c0a188e50c473f80156a43b97054266c8756acd58aa8d811283acd6c65006946611201446635306d52851e02566d51d8ccf834050c4566d0d010900b0f9a53eb322a5442651ca18d2c80e95c8e7f0030156a43b974d2a829399401a52ad93eb351a684c061593030030a94d0c1644b91165e0b938ec133c960ea7a149c9701e5da749c42098f56ef200301565d0f9a550527328034a55b27d665c0797d74c41030df0bc0fafdf8c76fa102a837a9852e4805a8d34473f9051a4e211d826131e9e49e1e02060061d2d05ca24535854947c6ca04621b70898d2c11695d5a753d001562a050c41443458fc7c5a0703804595884490005f95880127e22cb40e21028b2b11f8f97c1f070097a4708914aead0030156832007024f50fafdf8bd93b2842cd171244a068d315bc5d5b2082aa46221642a96ca8da6b566084ca394318d786964325eac116898d28118801567c15029b2d3513656acc3e9683804543110a370f8c4180152b68123510994728631af0d2c8131a436e1002ad022a050c4aa1728a29c27c1a24dd8b779001562a0d829c2040d9703e31434a41801668b81e44048d40c27400555a781a9d50645208fc3a3c1701c21235d9cc626a151a44e6b2202c4265169dd32ef0030156842e1208c0a9148146d33d1a56acc3e96838040f8c436e1060051655048d42e4b40488500631af0d2c849bb16ef2002ac5426051a5f8ca10af83ecd172f620061393538353aae03c2e03aece631350b4ee99,
  0x14f848844b4da1dc61b17a4c70ab1380188c05b9709c48049a42e8d74a4522ce1110814d1691051a762f078081d2ea202c8b710fc7c960c03a5c9576a3dcebd882b0384d4cabcc0a00d12d36877186c5e391924c70d3202ac4e005ba893c5c0c04012650819d8263612d03ace112cdaad1691f028762f1fcb67b28078081401874ba172a2202c8b712583095769957aac0e2bcc0b127280349f23a8d34931c0e4641b1793884080084c8c0d1b86498d3202ac4e00602190a5c250ac1447420e812a6168f51025338015ea24f17070600185ca81526a202c7409a2cbc792c0010c760f860bceb34b2ca2aa002c5424e0001c5c051533042c410325f6c37c2f25c0f1f0f8144348a402e8d74b3844d1691051a76099e4b0752680c461e02050064405874ba172a11d26880b1481a8b7115546960c1b022cb7b255da8f739ad92ac0e2bc8e635fac20469629454e1926124dac76f86c5e931c020020d1bb4c80ab138013e8642928560a23828829021a391c173c04c7e3e46ba4ead1070099c22088f1a2c30e470ee33320412eee48ba0cebe09918362f040041a376990000af43214c4180511c040f1f044783e0507008414810d1c1f2c2382e7809a35d27568b3844d16199020635fac2049e169756ca40da9d083a049dc66a34d0e4641b17938840800aa5b813230346e840aa0c689777245d0675f0f5102533ab838ad7986498d3202ac4e00602e5002b050d014414810d1c8e0b9e0268d749d5a2ce1134586640818d7eb0812785a771986c760e0128d341321938625d158fd12560716562be0faf620a76d8448a1926124da4d4e094ce5b5799d7c917425ddccd7bab838ad79b4c80ab1380180b9418ac14345a1781ea00d1845a00532893c5c120b4a6868e050061d2b85c9c004b1dc3418050cdacb40e9f828b3559ed9c52069ba28555494524a20d11016a15a11d2c5e079845ab15f988207d6c19586d01133dd28c0ba3d209f4c102364a060a4e44d4e094ce5b5799d7c917417456cd7bab838ad79b4c80ab138017eb953138903102884c4233029036a00d2a570a35a8014c9e308905a24024448c0b61ae48a95003317e5d240ac565349a8834469127d30c12492a5c12012f48e1122a082a851b830020b1ca503097712282ca175a25c851522e03c6e092ece67338124da2a1683c760917a1ca61a02050061f2c0649e78099dc687167874b417289f066816d1756ca4139d4f4b77924dd8696400156272113d3a13232e83c840aae4e4831b0a00c0a18b045ab779205b4a41389c9414018649e78099dc68753d05ca27c19801562a168b456ff601a502da5209c00ab3b8d1706007aa23a5f4b11a448590b05404e0612d309e0d284664d4e2e03cbb39924da2a18844780b18070081f2d9f8287b9028da61b1a2d598635e1a590b7791756ca413801567c19c748c0b549908a9212014a0eb11980426534b20223c249b49a9c5c0797673150c416305bbc800ab5087466340d0103e5b3f050fad5590756acd58aa8d811283acd6c650068f7205198448051198d4c1b54a1478091d8cc3a30051d53eb32e09c42651ca18d2c8002ad4827408a86800559f036340206d021d1e1f59e10,
  0x1012dd365d15b15f2112412a5cbe0faf46acd7bab838ad1d30dba0f22200684936aece6ab13801802b18ae8bc0f62490c2b52ea54062351068880b50aa08e93291793e6520a28b00e2bac0926d399c012350791100342dabd9af7570715a3a5589c00c05e8ac6a0a1fa3c868e4605cf0133a9591eea3bb483404680883e5b67b08fc1431040fad532b00f704590756aac2a034a2a10e8f0d01108441624e35b189a9950069465e33af8daca48ba0969e20a28b00e2bac0b6af57071a6405589c00c05eab13c722917a505d59884becd7b80180af4f920800e04195aece111e828d1751f59e7f6b2382e70092d1a68d479bd4869508fa32500693018555493d34d32000180a3481c8b4522517844d16c33d847c0a188207f6b19d82b40eac596b3559ed9c68089481a6e851b58e555493d34a20d27cbe2002894c8a80da9d6ea15a1781e615d94524c61011016c51511c48040001c5ccc10b25f6bc9700c4c4b4d8cce8b60f0b00e5d1d32decb979a6de06b649957a2f3c08ccc3135124dabb3983c88a56d30dba801a34c8000602b4563a0001c5c051533042c410325f6c37c2f25c0f2380c4c877192d36333a2d83c2c03b2decb979a6de08f738bcf0ac0e2bc72a34d13884c76f84c8c840aa0c6c1d180286819260c4d44936aece6ab138018080158d02e8d74a4522ce1110814d1691051a762f078083f1f06c76d3200011c860e0601e47040dd04353da70324605a644c451180134481900c4c0a21a38823f3c04c20023a9581e3b1fa3c34044605c3e5e47ba8eed2680899ec231040cac0590756aac2a034a2a134045624e35b18a6a8500693e5f100150ee01198d24185320d2eee48ba0daca33af87a881299c3a304a8e426464205506366990000af51200300b1cb30facf31b08e0125a34d9c2237a90d2a168ba8a00d4705caaa946a3d441a1f46542992644022454111d781f5f8ad9af748ba0b6af1ea215c1c568e8a693028908c0b61ae54ab64facc8a952e0d0926d399c1a6405589c00c0400ac14341786a1e080084c8c0d1ba102a00663094882400f014042387d7afb5f8ad9021668b80c000189930194ea086c08199d0580765bd936f0179e0626a028906a7b2302c8a95249b400c056974563a11345b0cf611f02862081fdac6760ad03ab165acd567b671a02252069ba1451491b58e555493d344405a885a474b27cbe5e078800a615c094c8a8869ad92655e8ed0e23332b038af34a5c740c00824cac56f29db61122a082a8523924da4b4da1dc6b60f2e468bb39b4c80ab1380180802e0ac1434051052043472382e7809a35d27568b3844d16199020635fac2049e16a8d3477199393e3f1f06c760e972f64ecd7ba45d0675f094ce1926124dad32000188c057a992c5c250ac1469051052043472382e7809a35d27568b3844d1619dc66640825ddc917419d7cae0e2b4ea635fac2043f1f278ca0e0128d341321938d2931c06c5e1926124da8771b4c80ab1380188c05b970561005024ca1746ba5229167088840a68b48828d3b1783c040e975101645b892c184abb51ee76990000ad492187c1a0c1d4309576a5dc4ac0e2282caf7ba24bacc9387008bc9707c7a0f,
  0x136b1cc2b512984b90b510693f0258b50f4143fb40aaa639048e26d1b9d86007379b88a6b169a04c061492c2c030a94d0c164497438040f960f0133a9a8fad83bb484666179e076874abb536f00d8ed024463be94299260309ea025904062c6408596f645b95741e5b93172f30c9a59afd1f8f9581c158c556270034582ae078b14e9e859401a5d5c95528c21012016c51511c48040001c509c0ca6500320414d4a353f08ccc2f3c0ed0e9576a6de0b979b1df4031632042cd7eb2dec0060ab4e26e220d8341436a94e01229034e6d02aa8cfc1436044f6d434b2ca2aa583f8de6e13018524b0b00c2a4d35b245631003315a7c3a860d4fe58b50dece3d050e8133eb60eed2680899e563f948f24f47b9da640003315a3e0c9a41443489051a900b9d8268d749d5a20067a38f03e2b028869120a3520173b04d1ae93ab459c2268b60f8143f948f24f0c0c01b0d54990f6d41201561021097d3c1a518d02e4b140190ee3139c446661da1d1ee71f8f9024466bf54299260309ea025905a640158c400c15bab41e4c00824700b18248ea1c23a3dce1b1d8fc7c0056a18300f060c02679279d5fc18019bd9c15281e8287d6c1dda4d01133d8462081fdac6760ad03ab3559481ab1659454268089b58e55549957a6b64b4c8000662b546161a0756ad659aacfc142903562cb3db38a29234044dd0a2202cdac72aaa48f0951068bab94f97d8420100158ade129910415544350a37060041238491d4fa5a058c1429940910363b0e11c980c074950ee325a6c7e89139a16c1e2b03858075cbcd1ee735b24b2ae1da1c5e7811999581c578d18efa2dac89ea0600c57673249b4626a0c9315627000ac621e5cbcd6e9b560d09525079597673600c400af158d014414810d1c8e0b9e0268d749d5a2ce1134586640818d7e7719ac2040b1ca7834a32b285324c06204884b208fc7c1b1d864984f5030062675f245d0977734c8000578ac1e562d072387c0a02d067f6b29d6eb40e9781e7b672c5965d4a9b824680891016b3559c54a6b5111d265206944ac615a9555249369cce03d441b594977706c76812221dc6b60f2e5384c0612c824f5030062bb398015ea31583cacba62080bc0f618d0ba952202c8e9329034a25630ad4aaa9510d4823f0e8f13e98080089525249b4264963be98031002bd582b070d21c1b2c854a0c35c9e8285c079f59e7f6b17d2c70092d1a646059bd486950915243135124da73382ece6cd7eb00623d4425ddc9d789856a0057a8ca22b2b284d01128034d6c629aa000a136150740a21a387e8f3c04d18173a9591eea3bb483404680883e5b67b08fc1431040fad532b00f704590756aac2a034a2a134045624e35b18a6a850068cebe36b2922e86990000af562893c400e0d46408008e0c00b1ca8d6a600797c680d1ba102a816e864989f4c12a4a8322840041324b00620061abcb82b070d0a216019f02815299fcb6868e078087b6706c5e6e8a82002555482d06a20d29d6ea15a11d2c19260c4d43d4425ddc9d78a7d301d1e0a4e4b80f2dd364a92aece603148346e840aa05ba8322840041324b00620061abcbe2b070d16e5e07a9862615d93c86b80f3184012,
  0x1311a02220029b58e253088ccc3b439957a6b64a55dab979ab0380f161fc102b18b4c80ab1380180ae5193828281d1b59a55532d03a72092cdaa71679f0287b2c86a0cba0f2dd364a062c49c4d4ca8034a55b27d665c1302470870c8ed0e9576ae5e6ac0e03c587f0407c7a4f21aac4e00602b9446e0a04c320d29a4caaa32302cd8112288cd2c528a9c04004f0680e2e50a6598212603192fb25a79781f5fbe40a2a620818ebb24a5cc00f2f86d86dd52b69001511998d6c965bd89e434291800c056a88b813040980a2532084bea80da7834a75ba85680052288be220d97d3c2d100144a6454434180153b6c16364105446661da1c00ad51211005c0405432994027450328401a0a26031181629839252e600797d68535411618a00d315bc9f812082ab16a205b45d5b1e828a4831f4b4ba0f07008b77186cb823330bcf03b43a55da9b782e5e6ac0e03c587f0407c7a4f21a148c2b18aac4e00602b94487370502619679f234c56f28cc2820a8900a816d1756c21312148ca483048840714304da9c0c86cb899402182c320422dca4f4e8dcec892a2e83c300385806b738914d62d340549426030d4fc29379c0246f131cda0192908ccc2f3c0ed0e9576a6de0b979ab0380f160ac62ab138015c7f040d81401410541b0d40b758420429198af9091097c1f609598ebb54ae0c00f2ea54880b24a50a80d27a74beb429aa1741e500696e9b4fa60952e5e8994658048e10e533a9342803239b02e4b14018a2a4139b876874abb572f3560701e2c0c9483e5b5ab5856315589c00ae3f9bc4cd268088ec1367958f28e210287e89208fcac0e08008b6b209924b2ae47b9d581c078b1a6405589c00c1571d0ac2063aed8a2a3003c08002ea5406262202c92942a034beb429aa1401a4f9740e2e6608592fb61be136f065bd8667d239b05006139b9465828a905631002f568ad378204cda40435481b060054edb058d9045d5499048051097c46661da1c00bd5a2b53e6f0417436a56d29d6e800a9781e856f98576c61031454040000c4c4923a6de0333e94548c37c01c5ccc10b25f6cb7b17566a9320900a212f88ccc005ead15a9f411bcba1d59aad62cb29034d0d32aaa400b451940b01542b7d02da63081481b62ae94eb754990bc0f12014bab31097d3c1a51b4cd2cb5807566ab50aa0a40d30a5caa940030968822812444470b22dc4892ea58301c0224c701b1780128860f02470942402ca80d22a54a6a82e0b5401a4f97c400553b6c4a6441055510d428dc18300c948fc143e960f6ce28a90dc47389bc8e6c0b92c500643b8c4e715b079769d51a689c9f608b1024411998768747b9d72f35607056315589c00ae078b0ac792c338441e02345b01d2d06c763f1f34c8000471f41e580a1eca07d2d050061c23864e07f681c8248f738fc7c0056a18e06e0b03c8ed458400f4143a04cfad83bb49a0226795998693c93d1ee75589da640002b4fc6e1f064e06d1b9d8e0121801cde6e229ac5a6813018524b0b00c2a5339b410c163f051125d3e96838040f960f0563db5d9c22688b0326945b95741e5b9319afd179e11ee75cbcd581c0d8ec7e3e158c5a6405589c00c15703c591f,
  0x10f1cd4c494a34586540699020535129cc67b6a18d7e6a088880ab0811a58a515392d30212fa78025d072b4120060288026e13018dc12149c8e2cf5c06cf8145bb8cfe52430a030260e95cec133ca38162e2102902441f8f8363b5398c4405002b0f474391709448200801e03008361a0b19a05ba1929308407e0a315f27d6aaf83eb20e9ec38bd2f31d76a95c2d55873531801e3b42024645410ac49c5f5a14d50a6018e05aa00d2b4125d0700180a24f0043ebd2f2fc56735312528541094d50a00d27d66ad0480180a22e839284815950425c0aa8034851ba8c680c1820488172583a5cbe0f86454280312d3687702f5603f4482464273427cbeb60da483056070e0122c038800ab979a55da59570ed0e2f3c08ccc00602b41269668a800ad1f0645434668a800ad51858683a3688400a12a0846aae0000158a24f100380032ab800006027c90400702072395700000a2400601633302b8000051278b838168b44a0300299449e2e00c669713000ee1a0c0284c2b668a800bf2e9205655158c400b6458586313570019a2a003089c36148187b27668a800c45e9709038892ec500056218b84a24100401c0d0a208670e1b442005a2b1447b0e4712e2600218381a0509e309d138c410cd152ec5000601b8a84e230a011164e89d2e265d8a062081e86400c337180a81a0a0662a9d138c41000371508c28010d9063d0c8014c80058ba1c3d0ca5c4c31042ec509d13b34540061304c01a0a0b222cd1500184bf0208e06bb1400112280a08844d320001a0ce0f0797628002e16c1b0c25c4c004a24830174888c008e4605c226d10800d46808840ce1c00190c4100716c36002c1581c091e864003a1c0240e31040005c2c038185631000a04c06028940600110800af75700000cd153d15c00002ec50f157000009d13bb95c000025c4ce857000009111b295c00001b442be5700000670e2bd5c000016c368857000003d0c9e55c00000c410675700000250186cbc0f52b84c2bb630818a2a0200006232202c924741914823f080082626038b9982164bed86f82bac1792e2eacc96984f069465850938a2aa580756ac133040c6c267089a2d859b548e6c3e05050063d9404e4a0a00d82193f8201e2c65bd8cabd11999581c6990056315589c00ae000e010260f8f52aed4394cbab34f069465828aa9424e580756ac133040c6c267089a2d832af5581c59b54f8143d940280360864fe085589da640002b826266c1f0d4d011064d2cf688fd18742b335faac0e34c80ab1380182ae0c86cbc0f52b84c2bb630818a2a0200006232eacc880b4f068924750938a2aa5807566d55ab04f81433040f6d731b099c2268b48ec133aa30f24f1f0283003038b8868b239b02e4b66084b40e1401992fb61be0aeb0139c5781f5b0797e4841914823f5da75469a080089c420986446662cab8cabd5cbcd96f6560701e2c3f821a640158c55627003015c1401939601d500696ac14facccc102e098c6c2048bd9c220d011a2d859b543a5a3e050f6ce3706546282790c3e3d32af5581c3f821a6405589c00c05705026190309ce2298bad83cbb8306cb27a0a1f5b0d01133d84620819d82b42c14542a5,
  0x400ad00a7c06a303074084101000003f080080041010f02002000740802098141e040004004982500c009f0190494030003c080c278209a030012806f35c00400ad00a71700100134061b5b80400b800a411c172000d1ae93ab459c1e68b0cc81039a9892943db50c6bf2a01161021097d3c1a50a655a4c260301d2525a6cba075181980012782000b7008ec3427074950ee325a6d6c1b0e96972723e05050063db384e6e37028162e40b75842062ae94eb73fb58bc0f5a02cc2b5600058e092e81c00a303050f6503e96828190e09c363b074950ee325a6d6c1b5c9c850362aaa4fed65a02c8e96018a4162e40b75842062ae94eb72f03cc2b560004ba076382400a33702816b56b1f8287d28858628a0b21cb87b2c86858615aa8800411f87478100103c824a0613538ad3c2e0362e03a2444b7388b4d015250980c290530d729f59b0002130293c10002e81d426869940b0005a28c163d1b9f00e252402c8e6c22a5586b927820005d14829f4c0008018e095030002002782092c00080026051e8dcf807129201647360a00c2738ad836b94e130184b4f2f03ebf0430d72454a9700a4f4d288020060004dc6e040980c291e91c48373e01c4a0411920564f4d15552a200b0d725c0280180bf041b8dc081301852725c06d6e9b254b97a0562ae88e962f03caaa930ad41e9f27a69440100300b805388980cb60d8a47ab94e0dcf8071293018481c30df04b4f00188bd2e1380aa235044a40d34b14a2a70027ca804370980c6e090a4e47167ae0367c0a2ddc67f2da18501e0207478100104c8c849306c5ec41c02072bc9703c0641482382e8d749d5a2ce]

theorem accepted : checkW (cnfC 3 35 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27425

open PEqualNP.Outside.L_lib_27425 PEqualNP.Outside.L_lib_27425.Chk in
theorem PEqualNP.Outside.L_lib_27425 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 11), (0, 25), (0, 32), (0, 33), (1, 4), (1, 9), (1, 21), (1, 24), (2, 4), (2, 10), (2, 12), (2, 21), (2, 31), (3, 6), (3, 19), (3, 20), (3, 22), (4, 19), (4, 20), (4, 22), (5, 26), (5, 27), (5, 28), (6, 7), (6, 11), (6, 18), (6, 30), (7, 8), (7, 28), (8, 11), (8, 18), (8, 25), (9, 27), (9, 28), (10, 14), (10, 19), (10, 23), (11, 13), (11, 15), (12, 26), (12, 30), (12, 31), (13, 17), (13, 18), (13, 26), (13, 29), (14, 28), (14, 31), (15, 26), (15, 27), (15, 32), (16, 28), (16, 29), (16, 34), (17, 26), (17, 28), (17, 29), (18, 20), (19, 34), (20, 29), (20, 34), (21, 27), (21, 32), (22, 24), (22, 30), (23, 28), (23, 34), (24, 28), (25, 28), (28, 30), (28, 33), (31, 32), (31, 33)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 35 (by decide) E0 col hcol)
