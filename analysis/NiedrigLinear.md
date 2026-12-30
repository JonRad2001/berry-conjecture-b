# Die lineare Schranke ohne Beschränkung der Mittel

Für Jonathan Radeck durch OpenAI Codex am 30.12.2026. **Papierbeweis.** Die asymptotischen Abschätzungen wurden nicht in Lean formalisiert. Die allgemeine Berry-Vermutung ohne Größenbedingung bleibt offen.

## 1. Behauptung und Beiträge

Es gibt eine absolute Konstante $C$ mit folgender Eigenschaft. Zwei unabhängige Bernoulli-Arme haben positive reelle Beta-Prioren mit Massen $s\le t$ und Mitteln $p_1\ge p_2$. Für die zugehörige Lücke $G_n$ bei insgesamt $n+1$ Beobachtungen gilt

$$
                      t\ge C n\quad\Longrightarrow\quad G_n\ge0.    \tag{1}
$$

Bei $s<t$ und $n\ge1$ ist die Ungleichung strikt. Die Konstante wird nicht numerisch bestimmt.

Die Grundlagen sind das Austauschargument und die Ordnung von Donald A. Berry, die Verschiebung des Horizonts von Liuning Peng und dem Projektteam in [SHIFT](../SHIFT.md), der homogene Vergleich von Rishi Popawala und die Beiträge zu [Linear](Linear.md) und [HochLinear](HochLinear.md). Wesentlich sind außerdem die Kontaktungleichung [CONTACT](../CONTACT.md), die unten in §2 bewiesene Integralformel und die beiden eigenen Hilfsrechnungen [NiedrigWege](NiedrigWege.md) und [NiedrigLeiter](NiedrigLeiter.md). Für die späte Phase des Vergleichs benutzen wir die Entscheidungen der wirklichen Politik. Die dafür nötigen früheren Vorzeichen folgen aus der Induktion über die Zahl der Beobachtungen.

Schreibe $A^+,A^-$ für die beiden möglichen Nachfolger eines Arms, $P_A$ für die Mittelung über sie, $[z]^+=\max(z,0)$ und $[z]^-=\min(z,0)$. Nach dem Austausch gilt $G_0=p_A-p_B$ und

$$
              G_{h+1}=P_A[G_h]^++P_B[G_h]^- .                      \tag{2}
$$

Die Lücke ist strikt zunehmend bei Erhöhung des ersten Erfolgsparameters oder des zweiten Misserfolgsparameters und strikt abnehmend in den anderen beiden Koordinaten. Dies folgt wie in [Schwelle §2](Schwelle.md) aus (2). Wir verwenden eine starke äußere Induktion über $n$ in (1). Für $n=0$ genügt die Mittelordnung. Es genügen stets gemeinsame Mittel $p_0=p_1=p_2$ bei den zugehörigen Massen. Bei $p_0$ oberhalb einer beliebigen festen positiven Schranke genügt HochLinear, mit hinreichend großem $C$.

### 1.1 Konsequenz für die Wechsel nach Misserfolg

Wir benutzen [CONTACT](../CONTACT.md) mit seiner eigenen Indexierung. Dort ist für $k\ge0$
$$
 L_k(A,B)=s_A [G_{k+1}(A,B)]^+-(s_A+1)[G_k(A^-,B)]^+,\qquad
 H_k(A,B)=s_A [-G_{k+1}(A,B)]^+-(s_A+2)[-G_k(A^-,B)]^+ .
$$
Die gemeinsame Induktion liefert $L_k\ge0$ für $A.a\le B.a$ und $H_k\le0$ für $A.a+1\le B.a$ unter der kleineren Berry-Aussage für Indizes $j<k$. Hier steht $A.a$ für den Erfolgsparameter und $s_A$ für die Masse von $A$. Es genügt, die kleinere Aussage bei Paaren mit größerer Masse mindestens $Cj$ vorauszusetzen, wenn die größere Ausgangsmasse mindestens $Ck$ beträgt. Tatsächlich nimmt sie beim Übergang zu Nachfolgern auf keiner Seite ab. Auch der Vergleich im zweiten Quotientenargument von CONTACT benutzt gegen den festen zweiten Arm nur einen Nachfolger des ersten Arms mit größerer oder gleicher Masse als zuvor. Die einzige weitere Anwendung der kleineren Berry-Aussage im Schritt in CONTACT vergleicht die beiden Erfolgsnachfolger. In der vorliegenden Anwendung sind die benötigten Indizes stets kleiner als der Index der äußeren Induktion. Diese Einschränkung wird hier am Papierbeweis abgelesen, der Lean-Satz verwendet die allgemeine, uneingeschränkte kleinere Aussage.

Benutze bei den wirklichen Entscheidungen im Gleichstand den Arm mit größerer Masse, bei gleichen Massen eine feste Wahl. Wenn $A$ vor dem Ziehen höchstens die Masse von $B$ besitzt und $B$ gewählt ist, gilt bei einem schon von der äußeren Induktion erfassten Index $l$ notwendig $p_A\le p_B$. Damit ist auch der Erfolgsparameter von $A$ höchstens der von $B$. Nach CONTACT (1) ist

$$
               G_l(A,B)\le0\quad\Longrightarrow\quad
                             G_{l-1}(A^-,B)\le0.                    \tag{3}
$$

Bei Gleichheit nach dem Misserfolg kann nur dann ein Wechsel zu $A$ in Frage kommen, wenn dessen neue Masse mindestens diejenige von $B$ ist. Dann hat $A^-$ aber strikt kleineres Mittel und kann nach der kleineren Berry-Aussage nicht gleichziehen. Somit gilt die Wechselregel aus NiedrigWege §1, auch bei vertauschten Rollen.

### 1.2 Bereich für die innere Induktion

Bei $t-s\ge n$ oder $np_0\le1$ genügt SHIFT. Wir setzen also $L=t$, $u=n/L$, $0\le t-s\le n$, $np_0>1$ und behandeln nur $p_0$ unterhalb einer genügend kleinen festen positiven Zahl. Wir können die obere Schranke für $u$ durch Vergrößern von $C$ beliebig klein wählen.

Mit $h\in\{0,\ldots,n\}$ für die Zahl der Beobachtungen nach der jeweiligen ersten Wahl betrachten wir beliebige Paare mit Massen $S,T$ und Mitteln $p_A,p_B$ im Bereich

$$
 \begin{aligned}
      |S-L|, |T-L|&\le n+2(n-h), & \max(S,T)&\ge Ch,\\
      S p_A&\ge s p_0,& T p_B&\ge s p_0/2,\\
      p_A&\le p_0+10(n-h)/L,&
      p_B&\le p_0+10(n-h)/L+C_0\sqrt{n+1}/L.
 \end{aligned}                                                       \tag{4}
$$

Die obere Schranke für $p_0$ und $u$ werden so gewählt, dass alle Mittel hinreichend klein sind. Dabei wird $C_0$ vorher groß genug festgelegt. Es gilt $p_A L\ge c/u$ und entsprechend $p_B L\ge c/u$. Alle gewöhnlichen Übergänge bleiben im Bereich der nächsten Stufe.

Mit $B(x,y,w)=(y-x)b(x,y,w)$ aus Konvergenz sei

$$
 Z^{\rm loc}=\frac{L(p_A-p_B)}{\sqrt{1-p_A}}
               +\sqrt{1+p_A h}\,
                  B(S/L,T/L,(h+1/p_A)/L).
$$

Wir wollen für eine hinreichend kleine feste Zahl $\rho>0$ durch Induktion in $h$ beweisen

$$
    |Z^{\rm loc}|\ge2\rho\quad\Longrightarrow\quad
                      \operatorname{sgn}G_h=\operatorname{sgn}Z^{\rm loc}.
                                                                         \tag{5}
$$

Wegen der Mittelordnung genügt der Test bei beiden Gleichheiten für festes $p_A$. Die entsprechenden $p_B$ sind innerhalb von (4). Sie weichen von $p_A$ höchstens um $C(1+u\sqrt{1+p_A h})/L$ ab, relativ also um $O(u)$. Dadurch gilt auch die untere Schranke für $T p_B$. Für $h=0$ gilt (5) wegen $B=O(u)$ unmittelbar.

Beginne an einem der beiden Testpunkte mit $p=p_A$, $P=\sqrt{1-p}$, $A_*=pL$. Wir halten diese Einheiten im Vergleich fest. Verwende $U,V,R,H,r,Z$ aus NiedrigLeiter §2 sowie $D_h=L G_h/P$. Für alle weiteren Stellen mit $p_A,p_B$ vergleichbar mit $p$ gilt wie in HochLinear §2.1

$$
               Z=\frac{\sqrt{1-p_A}}P Z^{\rm loc}+O(u).             \tag{6}
$$

Nach der Multiplikation stehen nämlich unter der Wurzel die Größen $p_A h+p_A/p$ und $p_A h+1$, und im Zeitparameter sind die Unterschiede $O(1/A_*)$. Am Testpunkt ist $Z=Z^{\rm loc}$ exakt. Es gilt $H\le C u A_*$ und $|B|\le Cu$ an allen hier verwendeten Stellen.

## 2. Kurze effektive Zeit

Sei $p h\le K_1$ mit beliebig großem festem $K_1$. Vergleiche (2) in den Einheiten des Testpunkts mit der homogenen Rekursion

$$
 d_0(z)=z,\qquad
 d_{l+1}(z)=\mathbb E[d_l(z+\zeta)]^+
                         +\mathbb E[d_l(z-\zeta)]^- ,
                     \qquad \zeta=(\xi-p)/P .
$$

Die Funktionen sind ungerade und nicht abnehmend. Die Lipschitzkonstante ist höchstens $(1+p)^l$. Dafür betrachte die Sekanten der positiven Teile der zwei zu vergleichenden Werte bei festem Kind. Die Steigungen der Funktion $[v]^+$ auf den entsprechenden Werteintervallen liegen zwischen null und eins, die der negativen Teile sind ihre Komplemente. Bei den beiden Misserfolgskindern liegen die beiden verglichenen Werte für den ersten Arm jeweils höchstens so hoch wie der entsprechende Wert für den zweiten Arm. Die Sekante für den ersten positiven Teil ist daher höchstens die für den zweiten positiven Teil. Bei identischen Endwerten wähle für den positiven Teil Steigung eins genau bei positivem Wert und sonst null. Die gesamten Koeffizienten aus Misserfolgen sind deshalb höchstens $1-p$, aus Erfolgen höchstens $2p$. Das beweist die Lipschitzschranke.

**Integralformel.** Sei $V_i(a,\lambda)$ die Wahrscheinlichkeit, dass ein bei $a$ beginnender Gang mit unabhängigen Schritten $\zeta$ nach den Schritten $1,\ldots,i$ stets mindestens $\lambda$ ist, mit $V_0=1$. Dann gilt
$$
      d_l(a-b)=\int_b^a K_l(\lambda)\,d\lambda,\qquad
      K_l(\lambda)=\sum_{i+j=l} V_i(a,\lambda)V_j(b,\lambda).
$$
Bei $l=0$ ist das unmittelbar klar. Betrachte nun den Schritt von $l-1$ zu $l$ für $l\ge1$. Wegen des nichtnegativen Integranden erhält man nach Induktionsannahme den positiven Teil nach einem Schritt am ersten Stapel durch Integration von $b$ bis unendlich mit der zusätzlichen Bedingung, dass der neue Startwert mindestens $\lambda$ ist. Mittelung verlängert $V_i$ des ersten Stapels um eine Stufe. Die beiden Beiträge in der Rekursion sind daher
$$
  \int_b^\infty \left(K_l(\lambda)-V_l(b,\lambda)\right)d\lambda,
  \qquad
 -\int_a^\infty \left(K_l(\lambda)-V_l(a,\lambda)\right)d\lambda.
$$
Die beiden Einarm-Integrale heben sich durch Verschiebung auf. Das beweist die Formel.

Für $z\ge\rho$ gilt $d_l(z)\ge c_{\rho,K_1}>0$ gleichmäßig für $pl\le K_1$ und hinreichend kleines $p$. Nehme in der Integralformel $a=z,\ b=0$. Für $\lambda\in[\rho/4,\rho/2]$ und $i\le\rho/(4p)$ bleibt der erste Stapel sicher über $\lambda$. Bei $pl\le\rho/4$ genügt $i=l$. Sonst gibt es mindestens $c\rho/p$ nutzbare Werte für $i$. Der zweite Stapel bleibt mit Wahrscheinlichkeit mindestens $c_{K_1}p$ für alle $j\le l$ über $\lambda$. Dazu genügt zuerst ein Erfolg und dann in jedem vollständigen Abschnitt der Länge $\lfloor 1/(8p)\rfloor$ wenigstens ein Erfolg. Die Wahrscheinlichkeit je Abschnitt ist nach unten fest positiv und die Zahl der Abschnitte ist beschränkt. Der mögliche letzte Teilabschnitt kostet höchstens einen festen kleinen Höhenbetrag. Das beweist die gewünschte Schranke.

Bei Vergleich der echten normierten Rekursion mit $d_l(R)$ nach einem Präfix mit $f$ Erfolgen gilt

$$
      |U|+|V|+|R|\le C_{K_1}(1+f),\qquad
      |p_A-p|+|p_B-p|\le C_{K_1} p u(1+f).
$$

Dies folgt aus den Präfixformeln von NiedrigWege §1 und den Testbedingungen. Die Misserfolgsschritte in den Höhen weichen höchstens um $C_{K_1}p u(1+f)$ vom homogenen Schritt ab, die Erfolgsschritte um $C_{K_1}u(1+f)$. Der Fehler eines Schrittes an der Vergleichsfunktion beträgt daher höchstens $C_{K_1} p u(1+f)^2$, mit der Lipschitzschranke und $d_l(0)=0$.

Bis zum Überschreiten von $\eta A_*$ Erfolgen ab dem Start sind die tatsächlichen Erfolgswahrscheinlichkeiten höchstens $Cp$. Die Ausrollung des Unterschieds mit Sekanten hat jetzt auf den beiden Misserfolgsästen gesamte Koeffizientensumme höchstens eins, da auch $G_l(A^-,B)<G_l(A,B^-)$ und die beiden Vergleichswerte in derselben Ordnung stehen. Auf den Erfolgsästen ist die Summe höchstens $Cp$. Somit hat die Summe aller Gewichte, jedes mit $e^f$ multipliziert, nach $d$ Schritten höchstens den Wert $(1+C e p)^d$. Diese Abschätzung gilt auch für das Abstoppen beim ersten Überschreiten, wenn man den gestoppten Beitrag unverändert mitführt. Die Summe der lokalen Fehler ist höchstens $C_{K_1}u$. Beim ersten Überschreiten sind die Vergleichswerte und die echte normierte Lücke durch $C_{K_1}(1+A_*)$ beschränkt. Für die wirkliche Lücke rolle dazu bei positivem Vorzeichen nur auf dem ersten und bei negativem nur auf dem zweiten Arm bis zum Blatt aus. Die erwarteten Beträge der Änderungen der normierten Posteriormittel sind durch $C\sqrt{l p}$ beschränkt, durch die Summe der bedingten Varianzen wie in HochLinear §7.1. Die Ausnahmekosten sind daher höchstens $C_{K_1}(1+A_*) e^{-\eta A_*}$. Da $A_*\ge c/u$ und $R=Z^{\rm loc}+O_{K_1}(u)$ am Start, folgt (5) in diesem Fall.

## 3. Lange effektive Zeit

Sei nun $ph>K_1$ mit $K_1$ später hinreichend groß. Für einen festen beliebig kleinen Koeffizienten $\varepsilon_0>0$ wollen wir an den beiden Erfolgskindern des Testpunkts zeigen

$$
 \begin{aligned}
           |D_{h-1}(A^+,B)-C_p(Z_A)|&\le\varepsilon_0\rho,\\
           |D_{h-1}(A,B^+)-C_p(Z_B)|&\le\varepsilon_0\rho .           \tag{7}
 \end{aligned}
$$

Hier sind $Z_A,Z_B$ die jeweiligen Lagen in den festen Einheiten des Testpunkts und $C_p$ ist die ungerade Funktion aus NiedrigLeiter (2). Insbesondere ist $p$ für beide Vergleiche dasselbe. Nach den Schrittformeln und NiedrigLeiter (4) gilt

$$
              Z_A=Z^{\rm loc}+P+O(u),\qquad
              Z_B=Z^{\rm loc}-P+O(u).                               \tag{8}
$$

Beim zweiten Schritt benutzt man $p_B-p=O(pu)$ am Testpunkt. Beide Kinder haben daher $1/2<|Z_A|,|Z_B|<2$ für kleine $\rho,u$.

### 3.1 Folgerung aus dem Vergleich an den Erfolgen

Bei $Z^{\rm loc}=2\rho$ hat die lokale Lage nach dem Misserfolg auf dem zweiten Arm weiter einen Wert größer als $2\rho$. Denn der Gewinn im unverschobenen Teil ist mindestens $cp$, die zeitliche Änderung im zweiten Teil kostet $Cup/\sqrt H$. Bei $Z^{\rm loc}=-2\rho$ gilt entsprechend nach einem Misserfolg auf dem ersten Arm die strikte obere Schranke $-2\rho$. Hier kostet die Änderung von $\sqrt{1-p_A}$ im Nenner des unverschobenen Teils zusätzlich höchstens $C(p/L)(1+u\sqrt H)\le Cup$. Der Faktor $\sqrt{1+p_A h}$ ändert sich um höchstens $Cp/\sqrt H$ durch die Zeit und die Änderung $O(p/L)$ von $p_A$. Die Änderung von $(h+1/p_A)/L$ kostet $O(1/L)$ wegen $p_A L\ge c/u$. Damit ist auch hier die Fehlergröße $Cup/\sqrt H$ im verschobenen Teil ausreichend.

Somit verschwindet nach der inneren Induktion jeweils der ungünstige Misserfolgsterm in (2). Die beiden Erfolgsterme liegen im festen Bereich von (8) mit ihrem wirklichen Vorzeichen nach (7). Nach Division durch $p$ ist ihr Beitrag bis auf Fehler $2\varepsilon_0\rho+O(u)$

$$
                         C_p(P+Z^{\rm loc})-C_p(P-Z^{\rm loc}).
$$

Dies hat das richtige Vorzeichen mit Betrag mindestens $c_*\rho$ durch NiedrigLeiter (2) im festen Bereich. Wir wählen $\varepsilon_0$ vorher genügend klein und dann die obere Schranke für $u$ klein genug. Damit folgt (5) aus (7).

### 3.2 Mehrere Anfangspunkte

Wähle eine kleine feste Zahl $\delta=\delta_0\rho$ mit $0<\delta_0<1$. Nehme $p\le\delta/4$ an, erreichbar durch die obere Schranke für $p_0$ und $u$. Setze $m=\lfloor\delta/p\rfloor\ge1$. Bezeichne ein zu vergleichendes Erfolgskind mit $(A',B')$ und seine Lage mit $Z'$. Um seinen normierten Wert nach unten abzuschätzen, ziehe zunächst rein als Parameteränderung $m$ Misserfolge von $B'$ ab. Die so entstandenen beiden Ausgangsarme heißen $\bar A_0,\bar B_0$. Dies ist möglich, weil die Misserfolgsparameter von der Größenordnung $L$ sind und $m/L\le\delta/A_*$. Für die obere Schranke ziehe entsprechend $m$ Misserfolge von $A'$ ab.

Auf den zwei unabhängigen Stapeln zu diesen Ausgangsarmen betrachten wir die $m+1$ Starts mit insgesamt $m$ Misserfolgen, aufgeteilt als $i+j=m$. In der unteren Variante hat jeder dieser Starts gegenüber $(A',B')$ mehr oder gleich viele Misserfolge am ersten Arm und weniger oder gleich viele am zweiten. Sein Wert ist also höchstens der des Kindes. Entsprechend liegen alle Werte in der oberen Variante darüber. Die Zeit nach der ersten Wahl an diesen Starts ist $h-1$. Ab dem Ursprung der zwei Stapel benutzen wir die Zeitzählung

$$
                   N=h-1+m,\qquad h_{ij}=N-i-j,\qquad M=pN.
$$

Mit $w_{ij}$ aus NiedrigWege (3) verwenden wir an den Starts die Gewichte

$$
 w_{ij}= \frac{\mathbf1_{\{K_i=J_j=0\}}}
              {(m+1)\Pr(K_i=0)\Pr(J_j=0)}\qquad(i+j=m).             \tag{9}
$$

Dabei sind $K_i,J_j$ die Erfolgszahlen der beiden Stapel ab null. Bedingt auf die beiden genannten Ereignisse haben die Fortsetzungen genau die Gesetze der jeweiligen Starts. Der erwartete gewichtete Wert dieser Schicht ist somit das arithmetische Mittel der zu vergleichenden Werte.

Für feste Stapel ist die Unterstützung der Anfangsfolge ein Intervall. Auf ihm sind die Gewichte höchstens $C/(m+1)$, weil die Wahrscheinlichkeiten der geforderten Misserfolgsfolgen mindestens $e^{-Cpm}$ sind. Der Quotient benachbarter positiver Gewichte ist $1+O(p)$ durch die prädiktiven Wahrscheinlichkeiten. Daher betragen Maximum und gesamte Variation höchstens $C/(m+1)\le C p/\delta$.

Die beiden Mittel am Ursprung sind $p(1+O(u))$ und es gilt $|U_0|\le C$, $Z_{00}=Z'+O(\delta)$, ebenso $Z_{ij}=Z'+O(\delta)$ an allen gewichteten Starts. Denn eine Änderung um einen Misserfolgsparameter kostet in den Höhen höchstens $Cp$ und in der Verschiebung höchstens $Cup$ durch die Schranken in NiedrigLeiter §2. Die Änderung der zugrunde gelegten Restzeit ist ebenfalls höchstens $m$ Schritte. Insbesondere liegt $|Z_{00}|$ zwischen $1/2$ und $2$. Es gilt $M+1\le Cu A_*$ und $M\ge K_1-1$. Nach NiedrigLeiter (13) stimmt die dortige Vergleichsfunktion $\bar A$ an den Starts mit $C_p(Z')$ überein bis auf

$$
                       C(\delta+p+u+M^{-1/2}).                        \tag{10}
$$

Die Konstante hängt nicht von der Wahl kleinerer $\delta,\rho,u,p$ ab.

### 3.3 Wahl der Entscheidungen beim Ausrollen

Wir stoppen beim ersten Überschreiten von $\eta A_*$ Erfolgen auf beiden Stapeln zusammen. Bis dahin und einen weiteren Schritt sind beide Mittel $p(1+O(u+\eta))$, durch die Präfixformeln von NiedrigWege §1. Somit sind die Annahmen der beiden Hilfsrechnungen erfüllt, mit den dortigen kleinen Konstanten und einem festen Vielfachen von $u$.

Nach $d=i+j-m\ge m$ Schritten ab den Starts liegt der Zustand in (4), auch wenn der Beginn dort nicht eingeschlossen war. Tatsächlich hat jede Masse sich gegenüber dem ursprünglichen Testpunkt um höchstens $1+m+d\le 1+2d$ geändert und die größere ist mindestens $Ch-m\ge C(h-1-d)$. Die Erfolgsparameter haben nicht abgenommen und die Erhöhung der Mittel ist höchstens $2(1+2m+d)/L\le10(1+d)/L$ aus den einzelnen Schritten und der vorgelagerten Parameteränderung. Daher gelten für diese Kinder die Vorzeichen der inneren Induktionsannahme, und die Entscheidungen der wirklichen Politik erfüllen NiedrigWege (2) durch (6). Außerdem ist der Index kleiner als $n$, sodass §1.1 die Wechselregel liefert.

Benutze auf den Schichten bis einschließlich $i+j=2m$ die Sekanten der positiven und negativen Teile zwischen $D_{h_{ij}}$ und $\bar A$ an der jeweiligen Zelle, mit derselben Wahl bei identischen Werten wie in §2. Diese Entscheidungen dürfen nach NiedrigWege von den späteren Regeln abweichen. An allen späteren Zellen benutze die tatsächliche Entscheidung $\pi$ mit der Gleichstandsregel von §1.1. Die Wahl ist jeweils dieselbe für beide Eingänge und hängt nur von den vorhandenen Präfixen ab.

Zur Fehlerrechnung sei $A^+,A^-$ jetzt ausschließlich die Aufteilung von NiedrigLeiter (5), mit $\bar A=A^++A^-$. Schreibe $E=D_{h_{ij}}-\bar A$. Der Vergleich der beiden positiven Teile am Kind ergibt den Ausdruck

$$
        [D_{h_{ij}}]^+-A^+=\pi E+e,\qquad
        [D_{h_{ij}}]^--A^-=(1-\pi)E-e,                              \tag{11}
$$

mit folgenden Werten für $e$,

$$
 e=\begin{cases}
       [\bar A]^+-A^+,& i+j\le2m,\\
       \pi\bar A-A^+,& i+j>2m .
    \end{cases}
$$

Für die erste Zeile gilt NiedrigLeiter (9) und die anschließende Bemerkung. In der zweiten Zeile gilt für eine feste Zahl $D_2$ nach (5), (6) und NiedrigLeiter (8)

$$
                  |e|\le C\rho^2\mathbf1_{\{|Z|\le D_2\rho\}} .      \tag{12}
$$

Außerhalb des Intervalls wählt die echte Politik nämlich genau die in (5) von NiedrigLeiter benutzte Halbseite für alle Verschiebungen. Der Faktor in (12) hängt nicht von einer weiteren Verkleinerung von $\rho,u,p$ ab, sofern $H_0$ von NiedrigLeiter nach der Wahl von $\rho$ hinreichend groß gewählt ist.

### 3.4 Summation der Fehler

Rolle (11) mit (2) und den Gewichten (9) aus. Wie in Hilfssätze §2 entstehen die Gewichte (3) von NiedrigWege mit je zwei vorigen Beobachtungszeiten. Der Vorgänger hängt nur von den vorhandenen Präfixen ab, daher hat der folgende Zug unter seiner Gewichtung die richtige bedingte Verteilung. Jeder innere Punkt trägt den lokalen Fehler aus NiedrigLeiter (10), jedes Blatt den Fehler aus NiedrigLeiter (11), multipliziert mit dem jeweiligen Gewicht. Die Zusatzterme $e$ an einer Zelle treten mit dem Gewicht $w_{i-1,j}-w_{i,j-1}$ auf.

Beim ersten Überschreiten der Erfolgszahlschranke werden alle Beiträge unmittelbar durch ihre Beträge abgeschätzt. Die normierte Lücke ist dort höchstens $C(1+A_*)$, wie in §2 durch Ausrollen auf dem jeweiligen Arm und die Varianzschranke, und dieselbe Schranke gilt für die Testwerte wegen $|U|+|V|\le C(1+A_*)$. Es genügt, die Eingangsterme dieses Randes einzeln abzuschätzen. Für feste Stapel gibt es bei insgesamt $F$ Erfolgen in den beiden vollen Stapeln bis zur Länge $N$ höchstens $(N+1)F$ solche Eingänge, da eine Überschreitung einen Erfolg verlangt. Alle Gewichte sind höchstens $C p/\delta$. Die Wahrscheinlichkeit von $F>\eta A_*$ ist höchstens $C_\eta e^{-c_\eta A_*}$ nach HochWege §4.1 mit vertauschten Erfolgen und Misserfolgen. Die ersten beiden Momente von $F$ sind durch $C(1+M)^2$ beschränkt, etwa durch die bedingten Binomialmomente der Beta-Mischung. Damit kostet die gesamte Ausnahme nach Cauchy-Schwarz höchstens

$$
                   C_\eta\delta^{-1}(1+A_*)^3 e^{-c_\eta A_*}       \tag{13}
$$

mit verkleinerter Konstante im Exponenten. Bei der Benutzung einer lokalen Aufhebung unmittelbar vor dem Stopp rechnet man beide Kinder des betreffenden Elternpunkts mit. Dann sind etwaige getrennt nachgetragene Kosten an den Austrittskindern ebenfalls durch (13) gedeckt.

Die ersten Schichten $i+j\le2m$ haben Gewichtssumme höchstens $C$ schon wegen der Zahl ihrer Elemente und der Schranke $C p/\delta$. Für den ersten Ausdruck in (11) von $e$ summiere die beiden Kindbeiträge am jeweiligen Elternpunkt. Die Aufhebung in NiedrigLeiter (9) liefert insgesamt höchstens $C m p\rho\le C\delta\rho$.

Für die folgenden Schichten benutze bei festen Stapeln die Variationsschranke aus NiedrigWege §6.1 mit $W=Cp/\delta$ und (12). Die Schichten bis $p(i+j)<K$ kosten nach NiedrigWege (25) höchstens $C\rho^2(K+1)\rho/\delta$. Alle späteren Schichten kosten nach NiedrigWege (5) höchstens $C\rho^2((K+1)^{-1/4}\log^2(K+2)+\sqrt u)/\delta$. Damit beläuft sich die gesamte Zusatzrechnung von (11) auf höchstens

$$
        C\delta\rho+\frac{C\rho^2}\delta
           \left((K+1)\rho+(K+1)^{-1/4}\log^2(K+2)+\sqrt u\right).    \tag{14}
$$

Diese Konstante ist unabhängig von der Wahl kleinerer $\delta_0,\rho,u,p$ und größerer $H_0,K$. In NiedrigWege (25) können wir etwa $D_1=2$ benutzen.

Für die Fehler der Vergleichsfunktion selbst verwende auf allen Folgeschichten NiedrigWege (24), wiederum mit $W=Cp/\delta$. Die Anfangsschicht $i+j=m$ wird separat mitgenommen. Dort ist $\sum_{i+j=m}\mathbb E w_{ij}=1$ nach (9) und auf der Unterstützung $|U_i|\le C$, $H$ vergleichbar mit $1+M$. Damit kostet diese Schicht nach NiedrigLeiter (10) höchstens $C_{H_0}p(1/A_*+u/\sqrt M+M^{-3/2})$. Die Schichtkosten aus NiedrigLeiter (10) summieren sich wie in HochLinear §6 mit der Schrittweite $p$ in der skalierten Zeit $k$. Der Faktor $1/A_*$ kostet nach der Summation höchstens $C u/\delta$. Die Terme mit dem Indikator für $|Z|\le D_3$ kosten bis auf feste Faktoren höchstens

$$
        \frac C\delta\int_0^M\left(
            \frac u{\sqrt{H(1+k)}}+\frac1{A_*}\right)\,dk
                           \le C u/\delta ,\qquad H=1+M-k .
$$

Die Anteile mit Gaußabfall kosten höchstens

$$
       \frac {C_{H_0}}\delta\int_0^M
       \left(\frac uH+\frac{\sqrt{1+k}}{A_*H}+H^{-3/2}\right)
                 \min\left(1,\frac{\sqrt H}{\sqrt{1+k}}\right)\,dk .
$$

Auch die Randterme der Summen passen in diese Schranken durch Vergleich mit den benachbarten Intervallen. Wie in HochLinear §6 ist die letzte Schranke höchstens $C_{H_0}\delta^{-1}(u+\log(M+2)/\sqrt{M+1})$. Die Blattkosten nach NiedrigLeiter (11) und NiedrigWege (24) sind ebenfalls darin enthalten. Damit beträgt die gesamte dritte Kostenart höchstens

$$
             \frac{C_{H_0}}\delta
                    \left(u+\frac{\log(M+2)}{\sqrt{M+1}}\right).     \tag{15}
$$

### 3.5 Wahl der Konstanten

Zusammen mit (10) ergeben (13), (14), (15) die gewünschte Schranke für das erwartete Mittel der Werte der Starts aus §3.2. Die obere und die untere Variante schließen den Wert des zu vergleichenden Kindes ein. Wähle die Konstanten in folgender Reihenfolge.

1. Wähle $\varepsilon_0$ aus §3.1 und danach $\delta_0$ klein genug für den Summanden $C\delta$ in (10). Dann wähle $K$ so groß, dass der von $K$ ausgehende fallende Anteil in (14) höchstens $\varepsilon_0\rho/10$ ist.
2. Wähle $\rho$ klein genug für die übrigen von $\rho$ fallenden Anteile in (14) nach Division durch $\rho$ sowie für die Hilfsrechnungen, auch für den späteren Ableitungsabschluss. Damit ist $\delta=\delta_0\rho$ fest.
3. Wähle $H_0$ hinreichend groß für NiedrigLeiter und danach $K_1$ hinreichend groß für die mit $M$ fallenden Anteile in (10), (15) bei $M\ge K_1-1$.
4. Wähle $\eta$ hinreichend klein für NiedrigWege, die obere Schranke für $p_0$ und dann $u$ hinreichend klein für alle verbleibenden Summanden und §2. Dies ist möglich wegen $p\le p_0+10u$ und $A_*\ge c/u$. Die bisherigen Wahlbedingungen können dabei jeweils mit beliebig kleineren festen Anteilen von $\varepsilon_0\rho$ erfüllt werden.

Damit folgt (7) für beide Erfolgskinder und durch §3.1 die innere Induktion (5).

## 4. Ableitung bei gemeinsamen Anfangsmitteln

Kehr zum eigentlichen Anfang zurück mit $p=p_0$, $P=\sqrt{1-p}$, $A_*=pL$ und $M=pn>1$. Die Stapel beginnen bei null, $U_i=L X_i/(s+i)$ und $V_j=L Y_j/(t+j)$ wie in NiedrigWege. Die Lage für die wirklichen Entscheidungen ist jetzt

$$
 \widetilde Z=\frac{\sqrt{1-p_A}}P Z^{\rm loc}
                   =U_i-V_j+c_{ij},\qquad
 c_{ij}=\frac{\sqrt{1-p_A}}P\sqrt{1+p_A h}
                      B(S/L,T/L,(h+1/p_A)/L),                      \tag{16}
$$

mit $S=s+i,\ T=t+j,\ h=n-i-j$. Am Ursprung ist $c_{00}\ge0$ und nimmt beim Erhöhen von $s$ bis $t$ ab, da $B=(y-x)b$ und $b$ glatt und positiv ist. Bei $c_{00}\ge2\rho$ genügt schon (5). Wir betrachten $0\le c_{00}<2\rho$.

Die Ableitung auf offenen Intervallen mit festen Entscheidungen lautet wie in Linear (29)

$$
             -\frac{L^2}P\,\partial_s G_n
                    =\mathbb E\sum_{i+j\le n} w_{ij}
                           \frac{L^2}{(s+i)^2}X_i d_{ij}.           \tag{17}
$$

Hierbei entsteht $w$ ab null mit Gewicht eins aus NiedrigWege (3). Bei identisch verschwindender Kindlücke benutzen wir dieselbe Wahl nach §1.1 an beiden Eingängen. Dies ist erlaubt, da die Ableitung dieser Kindlücke dann null ist. $d_{ij}$ ist am Blatt eins und sonst die nichtnegative Differenz der positiven Teile der unskalierten Geschwisterlücken nach dem ersten Arm. An inneren Punkten gilt wie in HochLinear (25)

$$
                 d_{ij}\le (p_A-p_B)_+
                           +\frac C L(1+\sqrt{n p_A}).              \tag{18}
$$

Denn auch hier hat der erste Erfolg eine Mitteländerung höchstens $C/L$, und für die nachfolgenden Schrittvarianzen bis zum Ende auf dem ersten Arm allein genügt die Martingaleigenschaft seines Mittels. Der Erfolg ändert den Einsatz im Wurzelausdruck höchstens um $Cn/L\le Cu$.

### 4.1 Die ersten Eingänge im Falle eines nichtpositiven Werts

Wir zeigen bei $G_n\le0$, dass an den beiden Achsen genau die jeweiligen Erfolgskinder aktiv sind. Es gilt $G_{n-1}(A^+,B)>0$, wenn $s+1\le t$ durch die kleinere Berry-Aussage und die strikte Mittelordnung, sonst durch strikte Koordinatendominanz. Ebenso ist $G_{n-1}(A,B^-)>0$ durch die kleinere Berry-Aussage. Wäre $G_{n-1}(A,B^+)\ge0$, gäbe (2) schon $G_n>0$. Es bleibt also nur

$$
                        G_{n-1}(A^-,B)<0                             \tag{19}
$$

zu zeigen. Die schwache Form folgt aus CONTACT (1). Für die Striktheit verwenden wir die zusätzliche Information an den beiden Erfolgsnachfolgern, wie im [Vergleich für einen möglichen Vorzeichenwechsel](../CRITICAL.md).

Nehme Gleichheit an. Setze $m=n-1\ge1$. Dann ist $L_m(A,B)=0$ und $H_m(A,B)\ge0$. In der rechten Seite von CONTACT (2) gilt $H_{m-1}(A,B^+)\le0$ aufgrund der Erfolgsparameter, $H_{m-1}(A,B^-)\le0$ wegen $G_m(A,B^-)>0$ und $L_{m-1}(A^-,B)\ge0$ aufgrund der Erfolgsparameter. Außerdem ist $G_{m-1}(A^+,B^+)\ge0$ nach der kleineren Berry-Aussage, da beide Erfolgsnachfolger die Mittel- und Massenordnung haben. Daher werden am Paar $(A^+,B)$ keine negativen gegnerischen Beiträge abgezogen. Mit $a=sp_0$, $Q=[G_{m-1}(A^{++},B)]^+$ und $R=[G_{m-1}(A^{+-},B)]^+$ ergibt sich
$$
          L_{m-1}(A^+,B)=(a+1)Q-(a+2)R .
$$
Hier ist $Q>0$ wegen $G_{m-1}(A^+,B^+)\ge0$ und der strikten Koordinatenordnung.

Die erste Quotientenschranke in CONTACT ist für $Q>0$ strikt. In der Tat wächst bei festem Gegner und fester Masse $M$ der Quotient des positiven Teils durch den eigenen Erfolgsparameter $w$ strikt zwischen $w$ und $w+1$, sobald der Wert am rechten Endpunkt positiv ist. Bei einem Zug folgt dies aus dem positiven Gegnermittel. Im Schritt hat das eigene Mittel der Kinderquotienten nach dem Teilen das Erfolgsgewicht $(w+1)/(M+1)$ und den Vorfaktor $(M+1)/M$. Beim Übergang zu $w+1$ ist das rechte Erfolgskind positiv, sein Quotient nach Induktion strikt größer als der Quotient am geteilten mittleren Kind. Das rechte Misserfolgskind ist gerade das linke Erfolgskind. Die abgezogenen, durch $w$ dividierten Kosten steigen nicht. Also ist $L_{m-1}(A^+,B)>0$. CONTACT (2) ergibt damit $H_m-L_m<0$, den Widerspruch. Das zeigt (19).

Alle vier Vorzeichen an den ersten Eingängen sind somit strikt. Sie bleiben auf einer offenen Umgebung in $s$ erhalten. Wir führen (17) auf den offenen Stücken dieser Umgebung aus, auf denen auch $c_{00}\le2\rho$ gilt.

### 4.2 Eine gemeinsame untere Schranke

Bis zu insgesamt $\eta A_*$ Erfolgen haben wir nach (5) die Bedingung NiedrigWege (2) für die Lage (16). Die wirklichen Entscheidungen an den Kindern erfüllen wie in §1.1 die Wechselregel. Schreibe

$$
                 c_{ij}=(T-S) f(i,j,U_i)/L.
$$

Wie in HochLinear §7 ist $f$ positiv und bei fester Höhe nicht zunehmend in jeder Beobachtungszeit. In der Tat liefert die Wurzel $\sqrt{1+p_A h}$ die relative Abnahme mindestens $cp/(1+ph)$, die Änderung von $b$ kostet relativ höchstens $C/L$. Es gilt $(1+ph)/(pL)\le2u$. Die Lipschitzkonstante von $c$ in $U_i$ ist höchstens $1/2$ durch Differentiation, weil $|\partial_{U_i} p_A|\le C/L$, der Anteil des Zeitparameters $1/(p_A L)$ höchstens $C/A_*^2$ kostet und $p_A$ mit $p$ vergleichbar ist.

Gehe einen beliebigen aktiven Weg ab. Betrachte einen ersten Block mit neuem gemeinsamen Tiefstand, oder einen beliebigen späteren solchen Block. Wie in HochWege §7.1 sinkt das gemeinsame Minimum der **unverschobenen** Höhen $U_i,V_j$ durch den ganzen Block höchstens um $C\rho$. Bei einem ersten Arm und Stelle $e$ im Block mit $c_{ej}\le0$ ist nämlich $U_e\ge V_j-C_1\rho$. Bei $c_{ej}>0$ ist $c_{dj}\ge c_{ej}-|U_e-U_d|/2$ am Beginn $d$, also $U_e\ge U_d-4C_1\rho$. Für den zweiten Arm gilt das entsprechend. Die Anfangslage ist durch $2\rho$ beschränkt.

Jeder solcher Block lässt sich wie in NiedrigWege §3.1 einem Abschnitt mit einem Erfolg und anschließendem Erreichen des eigenen Minimums bis auf $C\rho$ zuordnen. Beginnt der Block mit einem Erfolg, benutze den eigenen Abschnitt bis zum neuen Tiefstand. Beginnt er mit einem Misserfolg, so kann er nur nach einem Wechsel zum größeren Arm auftreten. Der vorhergehende Block begann mit einem Erfolg, da die ersten Eingänge nur Erfolge zulassen und zwei solche Wechsel nacheinander unmöglich sind. Bei einem neuen Tiefstand auf dem größeren Arm ist die gegnerische Höhe am Ende des vorigen Blocks höchstens $C\rho$ über dem neuen Tiefstand, weil die Verschiebung dem größeren Arm entgegenwirkt. Dies gibt den benötigten Abschnitt auf dem anderen Stapel. Jeder Block wird höchstens zweimal benutzt.

Verwende daher die einarmigen Rückkehrzeiten aus NiedrigWege §3.3 jetzt unmittelbar für $U_i,V_j$. Mit der größten Tiefe $D$ auf dem Weg gilt durch (10) jener Notiz

$$
                        D\le C\rho(D+B_*),
$$

wobei $B_*$ eins plus die Summe der beiden Größen $B(W)$ aus NiedrigWege §3.3 ist. Die Stapel werden dort bei Überschreiten von $\eta A_*$ eigenen Erfolgen gestoppt. Es folgt für kleine $\rho$ auf allen zulässigen aktiven Wegen gleichzeitig

$$
                  X_i,Y_j\ge-C\rho B_*                               \tag{20}
$$

an sämtlichen Präfixen. Der exponentielle Schwanz von $B_*$ wird mit der folgenden Erweiterung benutzt.

### 4.3 Ein Weg und die übrigen Möglichkeiten

Bei den beiden auftretenden Längen des Wegs und der Stapel ist es wichtig, den richtigen Faktor in $p$ zu behalten. Nach der ersten Beobachtung teile die aktiven Wege in zwei Klassen nach dem zuerst gezogenen Arm. In jeder Klasse ist der erste Schritt ein Erfolg auf diesem Arm. Danach bilde aus dem aktuellen Zustand folgenden einzelnen Weg. Prüfe, ob es einen Arm gibt, dessen Misserfolgskind ebendiesen Arm auswählt. Es gibt höchstens einen solchen Arm, da $G_{h-1}(A^-,B)<G_{h-1}(A,B^-)$ und die beiden für zwei solche Fortsetzungen erforderlichen Vorzeichen unverträglich sind. Falls er vorhanden ist, ziehe diesen Arm mit seinem wirklichen nächsten Ergebnis. Auch bei einem Erfolg wird der gezogene Arm ausgewählt, durch die Koordinatenordnung. Andernfalls beende den Weg.

Dieser Weg hat einschließlich seiner ersten Wahl höchstens einen Wechsel. Denn jeder Wechsel wird bereits durch ein Misserfolgskind zugelassen, geht also zum zuvor größeren Arm und kann anschließend nicht in die andere Richtung erfolgen. Die Wahl der nächsten Beobachtung und der Stopp sind jeweils vor dem Lesen dieses Ergebnisses bestimmt.

Jeder andere aktive Weg muss an seiner ersten Abweichung einen Erfolg auf dem anderen Arm benutzen, oder beim Stopp einen Erfolg auf einem der zwei Arme. Für einen festen Einzelweg gibt es dafür höchstens vier mögliche vorhersehbare Stellen. Während jedes seiner höchstens zwei Blöcke bleibt das nächste Ergebnis des nicht gezogenen Arms dasselbe. Beim Stopp kommen höchstens zwei Stellen hinzu. Bei einem Wechsel gehört die Entscheidung, den bisherigen Arm nicht mehr zu ziehen, schon zum nächsten Block. Jede der möglichen Stellen kann an ihrer ersten Benutzung als Alternative festgehalten werden, ohne ihr Ergebnis zu lesen. Für die Wahrscheinlichkeit eines festen aktiven Punkts genügt die Betrachtung der Stellen innerhalb seines Vorgängerrechtecks, denn die erste Abweichung des Wegs zu ihm liegt in diesem Rechteck.

Wir benutzen daher zwei Arten von Schranken. Pro Schicht hat der einzelne beschriebene Weg höchstens einen Endpunkt, und es genügt die erste erzwungene Erfolgsstelle mit Wahrscheinlichkeit $p$. Für jeden Endpunkt außerhalb dieses Wegs sind zwei erfolgreiche Stellen erforderlich, die erste und eine der höchstens vier Alternativen. Bei der zweiten Vorgabe legen wir vorab sowohl die Alternative als auch den vorgesehenen Zielarm fest und summieren über die endlich vielen festen Möglichkeiten. Wir führen dabei den Indikator mit, dass die festgelegte Alternative auf diesem Arm tatsächlich erreicht wird. Bei Endpunkten mit vorgegebenem Vorgängerrechteck verlangen wir die Erreichbarkeit innerhalb dieses Rechtecks.

Zur präzisen Wahrscheinlichkeitsrechnung erzwinge an der ersten Stelle und gegebenenfalls an der vorab festgelegten Alternative auf dem vorgesehenen Zielarm einen Erfolg, sobald diese Stelle erreicht wird. Lasse alle übrigen Beobachtungen mit den gewöhnlichen bedingten Verteilungen folgen. Bei Nichterreichen bleibt die zweite Vorgabe aus und der mitgeführte Indikator ist null. Auf dem Ereignis, dass die beiden Stellen erreicht werden, hat die ursprüngliche Wahrscheinlichkeit dann den Faktor $p$ mal die prädiktive Erfolgswahrscheinlichkeit an der zweiten Stelle. Das folgt durch Ausmultiplizieren über Präfixe und gilt auch bei Abbruch vor dem Erreichen einer Stelle, wenn die zugehörigen Ereignisse dann weggelassen werden. Für die vollen Stapel mit insgesamt $F$ Erfolgen ist der zweite Faktor höchstens $Cp(1+F/A_*)$. Bei unabhängigen Bernoulli-Wörtern ergibt sich genau $p^2$, und die so geänderten Wörter unterscheiden sich bei gemeinsamer Erzeugung in höchstens zwei Einträgen von den ursprünglichen unabhängigen Wörtern.

Unter den wirklichen Beta-Verteilungen mit diesen höchstens zwei erzwungenen Stellen gelten weiterhin

$$
 \Pr(B_*>b)\le C e^{-c b},\qquad
 \Pr(F>\eta A_*)\le C_\eta e^{-c_\eta A_*},\qquad
             \mathbb E F^d\le C_d(1+M)^d                             \tag{21}
$$

für jede feste benötigte positive ganze Zahl $d$. Für die erste Aussage kann man jeweils den gesamten anderen Stapel festhalten, falls der zusätzlich erzwungene Erfolg auf dem betrachteten Stapel liegt. Der andere Stapel ist dann mit höchstens seinem schon fest vorgegebenen ersten Erfolg erzeugt. Die mögliche zweite Stelle ist auf dem betrachteten Stapel nach Festhalten des anderen weiterhin vor der jeweiligen Beobachtung bestimmt. Für den Stapel ohne Zusatzforderung genügt seine eigene ursprüngliche Verteilung mit etwaiger erster Vorgabe. Bei der Auswertung von $B(W)$ in NiedrigWege §3.3 ist eine kurze Wartezeit bis zu einem nicht erzwungenen Erfolg innerhalb von $r_0$ Schritten bedingt höchstens mit Wahrscheinlichkeit $Cp r_0$ möglich. Es gibt höchstens zwei Versuche, bei denen der erste Erfolg erzwungen ist. Bei $n$ Rückkehrzeiten mit mindestens $n/2$ kurzen Versuchen sind somit mindestens $n/2-2$ durch die erste Schranke erfasst. Summe über die höchstens $2^n$ Teilmengen und die Wahl von $c_0$ in NiedrigWege ergeben exponentiellen Abfall.

Für die beiden anderen Aussagen dominiere jedes Wort durch zwei zusätzliche Erfolge und ein gewöhnliches Beta-Wort mit um zwei erhöhter Erfolgsform und um zwei gesenkter Misserfolgsform, also derselben Masse. Dies ist möglich, weil die bisherigen Erfolge des wirklichen Worts die des Vergleichsworts um höchstens zwei übersteigen können und die Erfolgswahrscheinlichkeit außerhalb der erzwungenen Stellen damit durch die Vergleichswahrscheinlichkeit dominiert wird. Die Kopplung benutzt an jedem Schritt dieselbe gleichverteilte Zahl für beide Ergebnisse. Die erforderlichen Formen sind positiv und die Vergleichsmittel von der Größenordnung $p$. Die Aussagen folgen wie in HochWege §4.1 und HochLinear §3.2 aus der Beta-Mischung.

### 4.4 Negative Beiträge der Ableitung

Auf dem Teil $F>\eta A_*$ gelten ohne jede Höhenbeschränkung $|X_i|+|Y_j|\le C(M+F)$ und im Innern nach (18) $d_{ij}\le C(1+M+F)/L$. Die Beiträge der einzelnen Wege werden nach §4.3 mit einem Faktor $p$ gezählt, mit einem Punkt pro Schicht. Die übrigen erhalten den Faktor $Cp^2(1+F/A_*)$ und höchstens $l+1$ Punkte pro Schicht $i+j=l$. Somit betragen die Zählfaktoren am Blatt $Cp$ bzw. $Cp^2(n+1)$ und im Innern $Cpn/L$ bzw. $Cp^2(n+1)^2/L$, jeweils höchstens $Cp(1+M)$ bis auf den schon angegebenen Faktor $1+F/A_*$. Mit (21) kostet die ganze Ausnahme nach Cauchy-Schwarz höchstens

$$
                     C_\eta p(1+A_*)^5 e^{-c_\eta A_*}.              \tag{22}
$$

Betrachte nun $F\le\eta A_*$. An einem aktiven inneren Punkt mit $X_i<0$ ist

$$
                        d_{ij}\le C(\sqrt M+\rho B_*)/L              \tag{23}
$$

aus (18), (20) und $M>1$. Der Beitrag des Zusatzterms $\rho B_*$ in (23) bei $B_*>\sqrt M$ ist insgesamt höchstens $C p\rho^2(1+M)e^{-c\sqrt M}$ mit (20), (21) und denselben Zählfaktoren. Bei $B_*\le\sqrt M$ genügt die erste Schranke mit einem festen größeren Faktor.

Für den einzelnen Weg jeder Klasse ist nach (20), (21) die Summe der negativen Höhenbeträge in Erwartung je Schicht höchstens $Cp\rho$. Für die übrigen Punkte zeigen wir mit $k=pl$

$$
 \sum_{i+j=l}\mathbb E\big[
   \mathbf1_{\{\text{betrachteter weiterer aktiver Punkt},\ F\le\eta A_*\}}
                 (-X_i)_+\big]
       \le C p\rho\,\frac{\log^5(2+k)}{\sqrt{1+k}} .                 \tag{24}
$$

Bei $B_*>D_k=C_7\log(2+k)$ genügen die höchstens zwei erzwungenen Erfolgsstellen in der Beta-Rechnung. Für diese weiteren Punkte sind beide Erfolgsstellen erforderlich. Nach (20), (21) beträgt der Beitrag je Punkt höchstens $C p^2\rho(2+k)^{-10}$ für genügend großes $C_7$. Sonst ist auf dem ersten Stapel an allen Präfixen bis $i$ die Bedingung $X_d\ge-C\rho D_k$ nötig und am Ende zusätzlich $-C\rho D_k\le X_i\le0$. Am zweiten Stapel gilt entsprechend $Y_d\ge-C\rho D_k$ für alle Präfixe bis $j$.

Schätze diese notwendigen Ereignisse zusammen mit den beiden geforderten Erfolgen auf den Präfixen der festen Längen $i,j$ wie in NiedrigWege §5.2. Aus $F\le\eta A_*$ behalten wir dabei die Erfolgszahlschranke $K_i+J_j\le\eta A_*$ für diese Präfixe bis zum Abziehen des Beta-Quotienten NiedrigWege (17) bei. Erst dann lassen sich die beiden Erfolge in den unabhängigen Wörtern mit dem Faktor $p^2$ erzwingen, wieder mit dem Indikator der Erreichbarkeit auf dem vorab festgelegten Zielarm. Bei festen ersten und zweiten Alternativen muss die Erzeugung nur bis zur ersten Abweichung im Vorgängerrechteck erfolgen, die übrigen Stellen werden ohne Änderung erzeugt. Gegenüber den ursprünglichen unabhängigen Wörtern vergrößern sich die nötigen Grenzen um höchstens eine feste Zahl, ebenso die für die Intervallschranke benötigte Breite. Die Höhenklassen und die Viertelzerlegung aus NiedrigWege §5.2 gelten daher mit einer festen Zahl von Änderungen. Auf beiden Stapeln wird Vorwärtsüberleben im ersten Viertel verlangt, auf dem ersten zusätzlich die Intervallbedingung in einem unveränderten mittleren Viertel. Mit (19) jener Notiz und der Gewichtung $(-X_i)_+\le C\rho D_k$ ergibt sich pro Punkt die Schranke

$$
                  \frac{C p^2\rho(1+D_k)^4}
                               {(1+pi)\sqrt{1+pj}}.
$$

Auf der ersten Hälfte $pi\le k/2$ kosten die inversen ersten Potenzen in der Summe höchstens $C\log(2+k)/p$ und der letzte Faktor in der Wahrscheinlichkeit höchstens $C/\sqrt{1+k}$. Auf dem Rest genügt die Summation der inversen Wurzeln. Dies beweist (24) mit der fünften Logarithmuspotenz. Insbesondere ergibt sich weil $\log^5(2+k)/\sqrt{1+k}$ beschränkt ist für alle aktiven Punkte der Schicht zusammen

$$
 \sum_{i+j=l}\mathbb E\big[
   \mathbf1_{\{F\le\eta A_*\}} w_{ij}(-X_i)_+\big]\le C p\rho.       \tag{25}
$$

Nach (23), (25) und dem dort behandelten Zusatzterm beträgt der gesamte negative Betrag in (17) einschließlich (22) höchstens

$$
       C p\rho\left(1+u\sqrt M\right)
                   +C_\eta p(1+A_*)^5 e^{-c_\eta A_*}.              \tag{26}
$$

### 4.5 Ein positives Rechteck

Für jeden Endpunkt $i+j=n$ mit $n/3\le i,j\le2n/3$ benutzen wir wieder zwei unabhängige Achsenereignisse. Wir zeigen für jede dieser Längen $m$ auf dem betreffenden Stapel eine Wahrscheinlichkeit mindestens $cp/\sqrt M$, auf der alle Punkte der Achse bis dahin aktiv sind und die Endhöhe $X_m$ bzw. $Y_m$ mindestens $c\sqrt M$ beträgt.

Hierzu reicht am ersten Stapel

$$
     X_l\ge\tfrac12+D l\sqrt M/L\quad(1\le l\le m),\qquad
                                 X_m\ge c_0\sqrt M,                  \tag{27}
$$

mit großer fester Konstante $D$ und kleiner fester Konstante $c_0>0$. Denn bei $X_l>0$ ist $p_A\le p+C X_l/L$. Auf der ersten Achse gilt daher

$$
                 c_{l0}\ge-C(l/L)\sqrt M-Cu^{3/2}\sqrt{X_l}
$$

durch (16) und $B=(y-x)b$. Auf der zweiten genügt $c_{0l}\le c_{00}+C(l/L)\sqrt M$ durch die Abnahme von $f$ bei fester Höhe wie in §4.2. Die Höhen $U_l,V_l$ sind feste positive Vielfache von $X_l,Y_l$ mit Faktoren von null getrennt. Somit genügen (27) und die entsprechende Bedingung für $Y$ durch (5). Auf den tatsächlichen Achsen gelten (4) ohne Ausnahmen.

Zum Nachweis von (27) arbeiten wir zunächst mit unabhängigen Bernoulli-Versuchen zum Parameter $p$ und bedingen auf den ersten Erfolg an der ersten Stelle. Setze $\lambda=D\sqrt M/L$ und

$$
     W_l=X_l-\tfrac12-\lambda l,\qquad
                  T=\inf\{l\ge1:W_l<0\},\qquad S=T\wedge m .
$$

Es ist $W_1=P-1/2-\lambda\ge1/3$ bei kleinen $p,u$. Nach der festen Überlebensschranke HochWege (12) ohne Neigung und mit Start bei der ersten Beobachtung ist $\Pr(T>l)\le C/\sqrt{1+pl}$ für $l\ge1$. Das Entfernen der negativen Neigung erhöht die Überlebenschance. Daher gilt $\mathbb E S\le C\sqrt M/p$. Die gestoppten ersten und zweiten Momente erfüllen

$$
  \mathbb E W_S=W_1-\lambda\,\mathbb E(S-1)\ge1/3-CDu\ge1/4,
             \qquad \mathbb E W_S^2\le C\sqrt M .
$$

Für das zweite Moment ist bei jedem noch zu lesenden Schritt der bedingte Zuwachs des Quadrats höchstens $p+\lambda^2\le Cp$, denn der Kreuzterm $-2\lambda W_l$ ist bis zum Stopp nichtpositiv. Auf $T\le m$ ist der Endwert negativ. Der Beitrag von $T>m$ und $W_m<c_0\sqrt M$ zum ersten Moment ist höchstens $C c_0$, weil $pm\ge M/3$. Für hinreichend kleines $c_0$ liefert Cauchy-Schwarz deshalb $\Pr(T>m,\ W_m\ge c_0\sqrt M)\ge c/\sqrt M$. Zusammen mit dem ersten Erfolg ist das mindestens $cp/\sqrt M$.

Die Übertragung auf die wirkliche Beta-Verteilung kostet höchstens einen festen Faktor. Für einen Stapel mit Anfangsmasse $s_0=s$ oder $t$ bezeichne $R(k)$ das Verhältnis der Wahrscheinlichkeit eines Worts der Länge $m$ mit $k$ Erfolgen zur eben benutzten unabhängigen Wortwahrscheinlichkeit. Die Quotienten

$$
       \frac{R(k+1)}{R(k)}
          =\frac{(s_0 p+k)(1-p)}{(s_0(1-p)+m-1-k)p}
$$

sind ab $k\ge p(m-1)$ mindestens eins. Es genügt somit eine untere Schranke bei $k\le pm+1$. Mit der verborgenen Erfolgswahrscheinlichkeit $\theta$ liefert Jensen

$$
  \log R(k)\ge
         -k\log\mathbb E(p/\theta)
         -(m-k)\log\mathbb E\big((1-p)/(1-\theta)\big)
        \ge-C\left(\frac m{s_0}+\frac1{s_0p}\right).
$$

Die letzten beiden Erwartungen sind $p(s_0-1)/(s_0p-1)$ bzw. $(1-p)(s_0-1)/(s_0(1-p)-1)$, mit $s_0p\ge c/u$. Damit gilt die gewünschte untere Schranke auch für die echten Stapel.

Sind beide Achsen aktiv, so ist jeder Punkt im zugehörigen Rechteck aktiv, denn im Innern liegen beide Vorgänger vor. Damit tragen die betrachteten Endpunkte zusammen in (17) mindestens

$$
             c n\frac{p^2}{M}\sqrt M=c p\sqrt M                      \tag{28}
$$

zum positiven Teil bei. Die Konstante kann vor der endgültigen Verkleinerung der Obergrenzen für $\rho,u,p_0$ festgelegt werden.

### 4.6 Schluss der äußeren Induktion

Da $M\ge1$ ist, bleibt (26) strikt unter (28) für genügend kleines $\rho$ und genügend kleine obere Schranke für $u$. Für den letzten Summanden in (26) benutze $A_*\ge1/u$. Dies fügt bei der Wahl in §3.5 lediglich eine vorher bekannte obere Schranke für $\rho$ und eine letzte für $u$ hinzu.

Bei einem nichtpositiven Wert der Lücke für $s<t$ bleiben die vier strikten Vorzeichen aus §4.1 in einer Umgebung erhalten. Die Ableitung nach $s$ ist dort auf allen offenen Stücken mit festen Entscheidungen negativ, solange $c_{00}\le2\rho$ gilt. Die Lücke ist bei festem $p,t$ stetig und stückweise rational mit endlich vielen Stücken durch den endlichen Entscheidungsbaum. Beim Erhöhen von $s$ nimmt $c_{00}$ ab. Somit würde eine nichtpositive Lücke sofort weiter fallen und könnte vor $t$ nicht wieder null erreichen. Auch $s=t$ selbst würde dann einen strikt negativen Wert haben, im Widerspruch zur Symmetrie. Das beweist den äußeren Schritt und mit NiedrigWege und NiedrigLeiter die Behauptung (1). $\square$

## 5. Abhängigkeiten und unabhängige endliche Prüfungen

In (1) steht $n$ für die Zahl der noch folgenden Züge, insgesamt sind es $n+1$. Die neue Arbeit behandelt das untere Ende der Mittel. Für die Kombination wählt man zuerst die obere Mittelgrenze dieses Beweises als feste Zahl $\kappa_0>0$. Für $p_1\ge\kappa_0$ verwendet man HochLinear mit dieser Zahl. Für $p_1<\kappa_0$ hebt man $p_2$ bei fester Masse auf $p_1$ an und arbeitet wie oben. Für $C$ genügt das Maximum aus der Konstanten von HochLinear und den hier benötigten unteren Schranken an $1/u$. Alle sind unabhängig vom aktuellen Anfangsmittel.

| Verwendete Arbeit | Benötigter Teil |
|---|---|
| [SHIFT](../SHIFT.md) | Fall $t-s\ge n$ oder $np_0\le1$ einschließlich der Striktheit |
| [HochLinear](HochLinear.md) und seine Abhängigkeiten | Alle Anfangsmittel $p_1\ge\kappa_0$ |
| [CONTACT](../CONTACT.md) | (1), (2) mit kleineren Berry-Fällen nach §1.1 |
| Integralformel | §2 dieses Textes für die untere Schranke bei beschränkter effektiver Zeit |
| [NiedrigWege](NiedrigWege.md) | (4), (5), (24), (25) für die lange effektive Zeit, die Rückkehrzeiten und der Maßvergleich für die Ableitung |
| [NiedrigLeiter](NiedrigLeiter.md) | (2), (8) bis (13) für die Vergleichsfunktion und die Zerlegung nach dem Argument |
| [Leiter](Leiter.md), [Waerme](Waerme.md), [Konvergenz](Konvergenz.md) | Wiener-Hopf-Identitäten, Minimumformel und die glatte analytische Gleichung |
| [Hilfssätze](Hilfssaetze.md), [Linear](Linear.md), [HochWege](HochWege.md) | Ausrollung, Intervallränder, Viertelzerlegung, Überlebensrechnung und Summation |

Die zwei neuen Hilfsbeweise können ohne Annahme der hier zu beweisenden Mittelordnung geprüft werden. NiedrigWege setzt die Wechselregel nur als Eigenschaft einer vorgegebenen Entscheidungstabelle voraus. Die Anwendung in §3.3 gewinnt sie aus CONTACT unter der äußeren Induktion, die Vorzeichen fern der Entscheidungsgrenze dagegen aus der inneren Induktion. Auf den Schichten, auf denen durch eine Änderung der Startparameter die jeweilige Induktionsannahme fehlen könnte, werden nur die Sekanten mit dem in NiedrigLeiter (9) beschriebenen lokalen Vergleich eingesetzt.

Der Aufruf `python -B niedrig.py` im Ordner dieser Datei benutzt nur die Standardbibliothek. Er prüft die folgenden endlichen Identitäten mit rationalen Zahlen.

* 6144 Paare von Ergebniswörtern prüfen die Intervallstruktur, die Wechselrichtung und die Erfassung sämtlicher 15360 Wege außerhalb der zuerst untersuchten Fortsetzung. Es gibt 32 beobachtete Wechsel nach Misserfolg. Dabei ist die Richtung entscheidend. Für $A=(21001/5000,78999/5000)$ und $B=(1,5)$ am Index fünf lassen beide ersten Eingänge nur Erfolge zu. Nach einem Erfolg und drei Misserfolgen auf $B$ ist $G_1(A,(2,8))<0$, aber $G_0(A^-,(2,8))>0$. Ein Wechsel zum größeren Arm auf einen Misserfolg ist somit tatsächlich möglich.
* 48 Ableitungswerte aus (17) werden direkt mit der Ableitung des optimalen Gesamtwerts bei den entsprechenden Entscheidungen verglichen. 24 Kontrollen betreffen die Minimalstelle und die Jensen-Schranke für den Quotienten der Wortwahrscheinlichkeiten in §4.5.
* 72 stationäre Austauschgleichungen für Gitter mit Sprüngen $(m,-1)$ und $m=5,31,127$ sowie die rechten Steigungen an null werden mit der endlichen Minimumformel verglichen. 128 homogene Rekursionswerte werden unabhängig durch Integration der Überlebenswahrscheinlichkeiten ermittelt.
* 162 Fälle prüfen den Likelihood-Quotienten des rückwärtigen Maßwechsels in NiedrigWege §5.1 durch Summieren aller Ursprungswörter.

Die endlichen Prüfungen ersetzen keine asymptotische Abschätzung.
