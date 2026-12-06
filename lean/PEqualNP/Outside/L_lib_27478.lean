import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27478.Chk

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

end PEqualNP.Outside.L_lib_27478.Chk

namespace PEqualNP.Outside.L_lib_27478
open PEqualNP.Outside.L_lib_27478.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 2), (0, 6), (0, 7), (0, 34), (1, 7), (1, 17), (1, 22), (1, 38), (2, 15), (2, 18), (3, 9), (3, 25), (3, 28), (3, 29), (4, 11), (4, 16), (4, 35), (5, 11), (5, 27), (5, 35), (6, 8), (6, 15), (6, 25), (6, 28), (6, 36), (7, 23), (7, 32), (8, 22), (8, 23), (8, 32), (9, 17), (9, 33), (10, 17), (10, 25), (10, 33), (11, 19), (11, 21), (11, 26), (11, 31), (11, 38), (12, 19), (12, 27), (12, 31), (12, 35), (13, 15), (13, 16), (13, 18), (14, 18), (14, 22), (14, 38), (15, 23), (16, 24), (16, 39), (17, 29), (18, 20), (18, 34), (19, 39), (20, 22), (20, 32), (21, 24), (21, 39), (23, 38), (24, 26), (24, 30), (25, 37), (26, 27), (27, 30), (28, 33), (29, 36), (29, 37), (30, 31), (30, 38), (32, 34), (33, 36), (33, 37), (35, 39)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242,  243,  244,  245,  246,  247,  248,  249,  250,  251,  252,  253,  254,  255,  256,  257,  258,  259,  260,  261,  262,  263,  264,  265,  266,  267,  268]

def words : List ℕ := [
  0x100b28420d1e326268a0b0fd161524a1cf2980c8c810698ca6cd635328a00c278f8ae3c895c97d5a58071481a5b5b9556813228247a575da35be9d7533610313c0dd02c61031636c38c001cee5399423c1748b011e7d3003c68082e99c666400230bc3613c7c5c02000b00e05148bc6a1001028020f20034725c079b0e4613481c5a0072978602b090223c02088a41e4002000b80f018c4bead67088a40d69b3caab409914e41237c58e314448ec1401068e4d872309a46e66038b4540613c74531b68c045e77048f587180039dcac52846c66068d34844cf669b824738e1c62213211801e5f5fa382e913f22cf63604174ce333215d768d6f8d5007d6bb46020073b14a0278e8590ed344ae4f4142c038fecc2dadc008a3e1ccad1c8934e1e8b1e0c46c0c0082c706a089b51442051051eca10b26263f4585492980c9a6329b3597cd005160247a575da35be9d75336103540001cee562940531b89aade23942801cec934140521489c4d56f11ca15902165a3c800a21a287e8b0a924d8114c064d3194d9ac500613c68d638050041a36038c060072fafc5e744705d227e159986d1867c005a76048f51adf4eba99b080039dcac328460866e091cd9e7188b48440e0104c84d119044526007810005d3380c560067178a0270346842c978b2d0caa0e0e812af270f490180185492980cab4dc9b35a75d4cd840e50417282c83ab163ad5f200729a45319091cd686f219c59c540683804d01114d5a1120b4c6613151781e0600174ce03158980c2b39185806d1ca402e0c008a4ca8f3a02c6a05178d0102e8a8247a8d6f8ccfecf80001cee5619406d18048e5043d241a02218019ad9017282c83ab17a05498da122a838dd822b5e43b4332842c98bb7ce4af37ad5f2cd84001ca6c159c8123b418f4906a088600669638549eb00eacdea1726b7048ac0e36e06ab788e50aaf37b7ce40064ad0d82b8b8000a32018b9a0221601da702189e18c2062c599ecd3db2800c2441bc6c2e034582c8b6aa1cf27e0a0c8107d6b8d5000062a20f4368b05d1e7d489d468081801c667f169d800c3460d85d15038b4ec313ab0840900bb1db0c54023cfa7e0a0d0107b698ccf2860b22d745a071f596595b15d768d6f801ce88388d85d140000c620715338441288b459c70091bd94735b9e8285a071f5a8595ca202c873c8c8107f6c0dd02c61031624c38834e1e8b1e0c46c0c0082c706a089b5083c048ec8e16018649cae0e2b4dc5f340d4ca05160247a575da35be0073aa8d0501c0a429130b21da6895c9e82858071fd985b5b9c824718884c5406001bd9a0317338442c03b46027d6b8bcee0069315145e2b14060048903cc2ae2e900a80d07008a6b30891000712f14025110ba44fc8f3a0d8102e038ccfe2d3b001868c1a0c22008199fc6e7e610812017629dd1e741701c5a2e010018f02038cc00d3460d0600487a949c0c5406c9aa75397d7c1f11015829c12974900b23a79d02673bf57afa52bb800ea5b9288820870309ea826a91801f5306d7afa52bb96c1e5cc315260120157e9b50a60465c2302d76ff24a7c00eb491288820868693eeb51b91481b4b0614eef4ab9800b954281250c,
  0x14fa5d02942202c925d1201542ec1197c00a7492108c20410103a590f951ac232402daa612296c00d823084346f0288cbe2130a9836d411a95d6d72ca78341c0228d32252e87ca8480591528800aa85c6836d25030a97825dce856f366161b2aa4d820078aecc646360818b01639e1a0221801d9e31168b80400028a4200207900b80f2fab4a40d69b3caab409914e41238c50df1661c55123b178d41401068e4d84c309a46e66038b454bb72c611adf048f400e7280f4123b238f50e1601b3042197432e3c9b483262615262c58e3f440e50468089ae2e9d362bcde00721b0564c43328423a04b35203d24108141801905181725001909b1f0e0289010b260ccd483804a420532de4e37490518ac0e26832ab262649200722b9383e0a9320cc810b804acb7938dd2cd43ab0389a0c8f012ab262649239230522e3b41a74d8af37801c86c358ae2e1d58bdd6a5170094300371ba42e4a4d45d93134e9b0828959b2000e4361ac56148ba41982121029971e1fa2d301900391909c4d1022e030b934325156071691755bc55e6f00324d82b0a44c60068d0c220cf8030840c58e8980c295d97d7e353ea382ec740a44fc368da35be007394054bb8931040d387b0e20311b030020b1c1a8226d899a60605160247a575db96308b3db1d02353e97d7e8e0ba44fc8d6f801ce501b8a57600018c40e2a67088251168b38e01237b28f4143fb60e71c63080fad462c49101669c3d163c188d81801058e0d41136c4cd303619fd0e7919020be681a9940a2c140184f1b048f4aebb46b7dcb180039ca0361546c42cb83b360ae212b7848e17bb6de8b02832626158fad5929b35ab4dcdd389a606e58c001ce6d280a626500b00d641d0cba000e45a2c1341428419c02564085c6f866bcd9686590755c1c1d025624f5593072461ea116ac900391586d0ac7c3ab37c2d5ece212b7848e18336e06c810b35e6ae0e2ac98140185e3e197432e3cb1638fd10394126cd6ad37374e200721a4530381b6848c810b7deccd43ad03a3c04acca03b23801b8ca580e02f1f12b8df0e1742c83a980cad4a29d25801c8b04d065d0194cba13a8d70094840a71c1c828f00391969a1f47840c76c30e007e0a338447b69b4c66860b018008b5d0145e5a070ba28d1671f596595b1c0246f8d9cd685406a24f453568d0105e8fb163a333200c56575da35be00739406c278dc598715178bc0800038a824020790c062b08904bd1f449e8680819990008c378d84f1b0104c541120818005e8f80c5626030ae44299081464896a340447c0a33d9a7b6503c866e091c640738f34e047f6c0dd02c61031636c38c0247a8d6f801cee528460020b1a834722e8b1b0e40716801cac2441bc6c2b04489146c08908146b1c1051e0a00b28420d1e326268a0b0fd161524a1cf2980c8c810698ca6cd635328247a9d75336103740a25a87c0a1ed946e091c640738f1fdb0c61031636c38c001cee5280a6422a094440c002f9a00a2c14018567213990da391902018011a9e8163b44058063143b4d16ba67088f4142d039a2ce3eb2cb2b6048f4aebb1ba04fed869c098c2062c6d87180039dca7128481146c08908146b1c1051e0a,
  0x11881c54ce1104a22d167001a4712f140084610b260ccd82b804ade1238df0dd7ab2de4b20eab23eb12785094e5232d59243450f5086c089ac90db382acda9935000d0270e92d38190c00d368c0b91c800a1d0247e8e1ca15904a72919566d4c9a800421e09c284a10b2de4cd82ab038de122bc9cdd7a86006b22885c949a26aacdadb38001c8c81385094030c9382a4657070700956bc8768665085928e1f028828c0b929341966c213aea003955498210f08c2165bc99285560707009579387a480c00c2a4f0b929601d4d0659b085abe53aea7221d66c81da0d326a559b4006b13920329b74a751ae21290814e1830fd1cc810b2e08dc1237deccd43ad03a3c04ac49e39230518e993536ce03b4190512b364001c86b13a1c143f4710d1ac826a70329b28a64d44144acd9000721ac4e146387562f75a945c0250c00dc6e90b92800e45926c2851282c5eeb57b3804ade1238e0edd8232842cd79ab838ad26858061925a703299352acdadb38001c8c84d09c284d091c59c6f21b40440e0134c6613150019c720801d201238b38de43680881c02698cc262a03000062b67c004c06610805268089058a77028bcbc0f1701cbabe169cd181763a05227e1b1e4623630ab91ee0159c8e6b4003a4aa50069e454060004804051904482d0111781ed381174ce0315b184026033150029328d0f2cf669ed94575a83c866e091c58ec3481855c735a0c46c002a9406c2a069e440c76c316247e0a34e1e7d6a17cd005162202c2803234f8873c89cc832040c46c8b1e001847a2b1406c3415034f200018c40e2a67088251169c3cbe68028b05006469f04e64190206abb68b38facb188d9163c00308e2501b0a81ac70a1fdb07b69b1840860b31500893d001848a3e0d576123790ce2ce07009a02208905a633098a8bc0f03000ba67018ac4c06149940a2f1a0205c0767c00667f169d8c2ae39ad000c32a8d8602a48130da39060041290058f800e9390ace44c729c8006c159302471659bd6a7c0a1581c7f6a96d748a0b224f434041edac333fb0920871d165783733001d27215825201644b5116ba3e050b40e3db28aeb537048e2ce68088fed8678c58c2069c3c0400629dc0a2f1701c62754805d1a7c190206a902caf11ee0038b46e66168d10e3a003a58472158252022678c5a2ce01000e012028bcdeb51701cac0e69c0862782dae98c20450598a80449e85a34438e800c2391606a0903241f4b60f2f03eb98630550a952938184d5535846d5308821abb7fa4db24b5011522ea132002a7409ba53cbf4da8530834a9dd247969215bcd985801e2e623a09f4b60f2f03eb98630550a952938184d5535846d5308821a4b50115227409afd36a14c1dd244637aedfe494fba8d8936086caa7969366160078b98c66c0288cc4253035846a80db5552a551928184f44135427609af5347548a9d044405884de7969215bcd985801e2ba491208c1a3787972fb5bbb97c1f5206d82a854a9400bc5d2989e88099dd42754893018448712d52d411b5cc4220293d4a25302a036a741084dea5772d83cbb362e5fc474f3a04c7969215bcd98586caa9360801e2ea7318cd8184bb912ada510690415,
  0x162c058e78680886007678c45a2e010000a2908009a6cf09914e412378d4e2b329034a2ac07900b80f309a40e2d00308bc5a2a0d85c2b012e4b00e44458aeb500308de5a1b0b80c350b22daa875c1f82856071f596595b1c050cf801edacc21031c825d5f0b4e68c0bb15008f3ea24f429328347e5b5ea45c200759506a320797d5a61211481a1201145640f219b8247367b4844d1190445204140019c702e1505828060a1646e091401a732294d5a12141781e0200184a8071a800e05c2a0b0500c020a002091b82c6a680e8b80e26030c4602b1680058280601c6a35050045c07048dc6230340740c00130180628159a4264200184b82c140300854591b82450069c59c53569cc8ad0111781e121433c626134808002a0301c82270ea1c74691b820020b1a8145e2e03b4e047f6c0c4f00063a38b854160a0184113bbdbaed622082a6208215b66761bc490004ba00c8510207cb41b2ab6046620835e146562bb84eed6e2002a856d99d86960c24dc4d530a78342002a8530834a88cb81d29894c0a376bc4900054a508e4f11b5d54d53093018200293d4a25302a218b80f2edce960c24db24b502002a7409a8530834a9dd24232e118164927a5584640818d5e501eaddfa454eb9890d985a15bc796919d8c00789203ebf7daf54cb80f12818bb7813d4aa80da9c9ea52f0800a4d5508cc4d611b54b01a0230538a34c894ba1f2a36616b77e874ac640818d5e501eb98906763001e249278612ee749b89741e4f06972ef50bb16efd4ab08c81031abca03d73120cec6003c54ea227aed87003eb2d9c9038048008a391b86a100393410355d8dd02c38031894ce4804c5406000145e2e038b4988b1e0c46c0c008246e680e8ccc803159f59611220980c70090ace4731c8a4966f5917558502323dc0595e02c7ce8133ac90474114d60640818cd86763001e2e6240206e7e1aaed2017619d91a7300239147c190b498081aa00667c620811817639e122751801c5a34040041a39361306e66150184e4d61c019c22688c85e2f020000e41018a10eb82b039a6cf3fb30b6b709914163e2caf11ee0003a4e65c140e4fc36042402e353d234e6880b0b00e8b1e0c46c0c008246e680e8ccc80b1f23dc00074a185c272681c5e77169cd88204605d86d663a05227e3d0506c083eb506a7a44059163c060041237340746664130186230158b4008e431f8500a039041e613497c822a0304004271583c50002e0a02403140000631038c19c221801da301179dd882061b58f4143eb51101643ae0ac0e69b3cfecc2dadce44a63a05167b1b020667c169cd181748b0026423003cbe681a9940a2c00238dc5c2c0a49620629dd87001701d9c90188c00c00018a01c0208910e01200318e46e16048084a231501a0074948a0460288cc4253035846a80db5552a551928184f4429ddeb80f13542b7729d8269237af5347548884b61b2911016bb7f9253e7969366160078bac8c480b225a88b5d1f0285a071ed94575a9b82471231fdb0c610314eed387b0e202e038c4ea900ba357c5c0797cd0353281458280309c3a871d1a46e2d1a020020d3c8ace48f70165780b1f1855c735a001d255281180003,
  0x1511e0267768bb84eed032f5347548aa414f1240008a0311b5552d93192818240293548232f884b6d78513d4478099dda2ee13bb40c7548bc49000539140e022aac5d4263300dd2fe4ab99029473a74cac57709dda067892000b92280c12b80f094c6bb7e2dddcd811b003ea40db5d54bf53a9d484c0335612bd4d2a41400769140c1b52a8d4e5f25030440527aac4a636c08dae590e0103e5733040ca060d948425b31b11ab095482800ed261140c1849b952ee45b079441a5cbbd42ec5300576ff75099d2004ab08a6b04fa5d7a9a73a740065261140c0c25a8c9e885206d520a002f174a62600502360431894352684c5406000145e2e038b4988b1e0c46c0c008246e680e8ccc803159f59611220980c70090ace4731c8a4966f5917558502323dc0595e02c7c007494800236c969ab090f011d8270e959dedd6b988c85141054440540a50425b0d948880b248350adb4b0608e4f4a83d26e55b079720a5dbc04a607892000a9052046c08631286a4d098a80c00028bc5c0716931163c188d81801048dcd01d19990062b3eb2c224413018e012159c8e6391492cdeb22eab0a04629ac0c81031b11d82747b80b2bc058f9ded174098ec0e75a7dcefd5b079720a5dbc0ce0d7892000a92483446d530b64b4200287808232e074a646059241cd7851dda2ee139152eed6206caa9e0d18820a17199584253028dda6706bc4900054a541e0c26a9c96a05f07ce81360a70f29327a957afa5b079720a5dbc000a93b1241c133aa80eed125031dc2726a9ddadc5f07d001560a710a963ca4c900b22a5d3c1a23a7942e341b69d0264a061d6024bb0caab127a9546ed49b957afa73bf56c1e5c82976f07892000a93383430936ca5d86800a99820836e9958aee13bb5a074099dd42635793018501e92d4ce6132f03eeb4fb0538854b1e5264805914124727ba5fcbf7da55cc253013d4af12400172a90508dab096c969d8270f011dec50e958c80333ac4a8026b989d42611015ce9d40a50425b0d9492ae674bf9e248002e48a2404b052418310412e510025100663200e34071997d5ad2111481acf66945646e091ce38d1809f5aec41030c12715b1601c575c2182c891d82802091b9a03a5d338980c2901b1d028b3d8accc36010347e5b5e801d654010a19f00169d800c338170a8280602400071800c5230038bceec41030dac7a0a34d9e7f661c8126f5a9581c7d6a16572880b21c742d1a020020b1c1a8226d019a45a5f34014580d1f96d7a8b3db1d023601001d6541480d585c079401a612114d6612251c02400631c8dc5e2a0b00809561701e50069848453598489470091cd9ed214808006f1ab1cf007180c00e2d1a020020b1c1a8226d019a45a05160a00c2b0117d7e2f3a2382ec33fa34f827320c8100d1f96d7a91708d46400759506c02018649c1723ab8383a04aade23942b2042cb47900143f4585492980cb36109d753904843450f5089b35ab4dc00368a406030c9382e4757070740955bc4728564085970766c15c4256f091c2f76dbd160500ac7d366b569b9ba711ea116ac900390da291240dcb19001a4522d1031602c73c340443003b3c622d17001a4c21700c5220,
  0xa9978002500c000000a9c004d032ec04005e000184d0313c06002500ddeb8000014e007e30004005d80950c0010009e03001d408810398c14a1018017000041d408460100180024c11804005080c164501924040023008ba2401000920202b5804001200846d90135412006b00a12ec04801aa09623b01200318284ef1243bc120076024184b5493d44d4119e026d7851dda24d03364047502001de09133ae1ae71ea4d82515798820672b87808e94f074a64605884c21b2c1252cd411a102ad78520dba6562bb84eed6812d404501b64048103bc490003a8115e62081407a672bb984c1e023a53c1d2991816492ebae1a240392d52213086cb0d411b5e146562bb84eed6e24db24501b6404f1240010207013a84c5558b9dfa66082d83c632aaedf81a0230010e94f074a646059252678099dda26562bb84eed6e20012b977a9836a5519d5404a0613d561f2d11406f1242a4144d03001b2024b2102a4805a0dba4729bb84e1c023b5881b2a988001f2d1d540a1762e5dea60da95464a0613d564501bc490a9051340c006ca0012005cbbd42ec5306d02dc3ab40c6c452979d82710015df0a11989520a7892000d7120143cb77eaedcee61325812eb4f9201647073a400956114d60640691406005c281007431001ca920c2d83c976daedf8840ab0010834a8017094401d08e0e0f2ddfabb7e3984cc0043a53c460592412eb0115562972899820450180170a0401d0c8620686126e24ab693c1a41055469942a5800a04b20092090612d4c4f512f03e7809afd3677491340c00601d08e081339c7ae97f1455eb80f18820bb7399d86960c255c6936ca8034800aadddc9f75bad3ea34ca152ca40d92016836e9958aa72f91cb8ee138880aed84884c2a90511406f124001aa2403899ce3d74bf8a2af5c078c4105db9ccec34b06126d94005506dd32b15dc274ab8ddad050068e81375a7d469942a58f2932402c8e5c110144a065bbb93eeb10979481b53a90eea1789208a0354828004d03099d70d738f526c128abcc41032b14ce577709c3c0476c24365874a783a536a08c8c0b6c98c925d6baa8425e25a8d481b53a908a0378921520a001344a060fb05f8bf53ae83c4c062dddc4b51a9036a703ae4064f]

theorem accepted : checkW (cnfC 3 40 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27478

open PEqualNP.Outside.L_lib_27478 PEqualNP.Outside.L_lib_27478.Chk in
theorem PEqualNP.Outside.L_lib_27478 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 6), (0, 7), (0, 34), (1, 7), (1, 17), (1, 22), (1, 38), (2, 15), (2, 18), (3, 9), (3, 25), (3, 28), (3, 29), (4, 11), (4, 16), (4, 35), (5, 11), (5, 27), (5, 35), (6, 8), (6, 15), (6, 25), (6, 28), (6, 36), (7, 23), (7, 32), (8, 22), (8, 23), (8, 32), (9, 17), (9, 33), (10, 17), (10, 25), (10, 33), (11, 19), (11, 21), (11, 26), (11, 31), (11, 38), (12, 19), (12, 27), (12, 31), (12, 35), (13, 15), (13, 16), (13, 18), (14, 18), (14, 22), (14, 38), (15, 23), (16, 24), (16, 39), (17, 29), (18, 20), (18, 34), (19, 39), (20, 22), (20, 32), (21, 24), (21, 39), (23, 38), (24, 26), (24, 30), (25, 37), (26, 27), (27, 30), (28, 33), (29, 36), (29, 37), (30, 31), (30, 38), (32, 34), (33, 36), (33, 37), (35, 39)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 40 (by decide) E0 col hcol)
