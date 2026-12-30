# Die lineare Schranke für Berry B

Für Jonathan Radeck durch OpenAI Codex am 30.12.2026. **Papierbeweis.** Keine Prüfung der asymptotischen Abschätzungen in Lean. Das allgemeine Problem ohne Größenbedingung bleibt offen.

## 1. Aussage und Grundlagen

Für $0<\kappa\le1/2$ gibt es eine Konstante $C_\kappa$ mit folgender Eigenschaft. Zwei unabhängige Bernoulli-Arme haben positive reelle Beta-Prioren mit Massen $s\le t$ und Mitteln $p_1\ge p\ge p_2$ für ein $p\in[\kappa,1-\kappa]$. Bezeichne bei insgesamt $n+1$ Zügen mit $G_n$ den Vorteil der vorgeschriebenen ersten Wahl des ersten Arms gegenüber der ersten Wahl des zweiten bei jeweils optimaler Fortsetzung. Dann gilt

$$
                 t\ge C_\kappa n\quad\Longrightarrow\quad G_n\ge0 .   \tag{1}
$$

Für $s<t$ und $n\ge1$ ist die Ungleichung strikt. Die Konstante wird hier nicht numerisch bestimmt.

Ausgangspunkt sind Donald A. Berrys Austausch und Ordnung, Liuning Peng und die [Arbeit zum verschobenen Horizont](../SHIFT.md) sowie Rishi Popawalas [Schritte 24 bis 28](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md). Die Beweise zum Zufallsweg stehen in [Leiter](Leiter.md), die glatte Gleichung und ihre Konvergenz in [Waerme](Waerme.md) und [Konvergenz](Konvergenz.md). Die [Hilfssätze](Hilfssaetze.md) enthalten die Reduktionen, die Rechnung mit Gewichten auf dem Gitter und die nötigen Randereignisse.

Nach Hilfssätze §1 genügt es, gleiche Anfangsmittel $p$ und $0\le\tau=t-s\le n$ zu betrachten. Die endlich vielen kleinen Horizonte sind dort ebenfalls behandelt. Bei $n=0$ genügt die Mittelordnung. Wir setzen $L=t$ und $u=n/L$. Hier genügt eine hinreichend kleine **feste** obere Schranke für $u$. Konstanten hängen nur von $\kappa$ und den jeweils bereits fest gewählten Größen ab.

Im Folgenden kommen drei Änderungen zusammen. Erstens führen wir die Rechnung im echten Beta-Modell mit einer veränderlichen lokalen Normierung. Zweitens behalten die Wahrscheinlichkeiten für einen Stapel die benötigten Faktoren auch ohne eine logarithmisch wachsende Höhenbeschränkung. Drittens verwenden wir die stationäre Lösung mit einem expliziten zeitabhängigen Zusatz. Nach der Mittelung aus §5.1 fällt die gesamte diskrete Korrektur außerhalb eines festen Intervalls wie ein Gaußprofil ab.

## 2. Zustände und Induktion

Die Größen $S=s+i,\ T=t+j,\ h=n-i-j,\ H=h+1$ gehören zum Gitterpunkt $(i,j)$. Setze $x=S/L,\ y=T/L,\ w=H/L$. Wir benutzen

$$
          c(i,j)=\sqrt H B(x,y,w),\qquad B=(y-x)b(x,y,w)
$$

aus Waerme und Konvergenz. Die Flussbedingung und die glatten Differentialgleichungen gelten exakt. Es gilt $|c|\le Cu\sqrt H$, $|\Delta c|\le Cu/\sqrt H$ für jeden Schritt und $b(1,1,0)=\sqrt{2/\pi}$.

Schreibe $\sigma(v)=\sqrt{v(1-v)}$. Die aktuellen Posteriormittel heißen $p_A,p_B$. Wir beweisen für eine hinreichend kleine feste Zahl $\rho>0$ und $c_0>0$ die beiden Aussagen

$$
 \begin{aligned}
      Z^{\rm loc}:=\frac{L(p_A-p_B)}{\sigma(p_A)}+c(i,j)
               \ge 2\rho&\quad\Longrightarrow\quad
                   LG_h/\sigma(p_A)\ge c_0\rho,\\
      Z^{\rm loc}\le-2\rho&\quad\Longrightarrow\quad
                   LG_h/\sigma(p_A)\le-c_0\rho .
 \end{aligned}                                                       \tag{2}
$$

Es genügen alle Mittel im folgenden mit der Schicht wachsenden Bereich,

$$
    |p_A-p|\le 2(i+j)/L,\qquad
    |p_B-p|\le 2(i+j)/L+C_0\sqrt{n+1}/L .
$$

Die Konstante $C_0$ werde vorab groß genug gewählt, dass bei festem $p_A$ beide durch $Z^{\rm loc}=\pm2\rho$ bestimmten Werte für $p_B$ in dem zweiten Bereich liegen. Für kleine feste obere Schranke von $u$ und großes $n$ liegen beide Mittel immer in $[\kappa/2,1-\kappa/2]$. Ein echter Übergang ändert das gewählte Mittel um höchstens $2/L$. Daher sind alle Kinder im nächstgrößeren Bereich enthalten. Durch die Mittelordnung reicht der Beweis von (2) bei den beiden Gleichheiten.

Für den Vergleich ab einem solchen Start mit $N=h$ verbleibenden Aktualisierungen halten wir $p_*=p_{A,\rm Start}$ und $\sigma_*=\sigma(p_*)$ fest. Wir schreiben ab dort

$$
 \begin{aligned}
   U&=L(p_A-p_*)/\sigma_*,& V&=L(p_B-p_*)/\sigma_*,&
       R&=U-V,\\
   r_A&=\sigma(p_A)/\sigma_*,&
   Z&=R+r_A c(i,j)=r_A Z^{\rm loc},&
   D&=LG_h/\sigma_* .
 \end{aligned}
$$

Für die Wahrscheinlichkeitsrechnung sind auch Starts mit $|Z|\le C_2$ für beliebig große feste $C_2$ zugelassen. Hier und später bedeutet $Z$ immer die in den Einheiten des festen Vergleichsstarts gemessene Lage. Beide Höhen sind echte Martingale mit gleichmäßig beschränkten Inkrementen und von null getrennter bedingter Varianz. Die Verschiebung $r_Ac$ ändert sich pro Schritt um höchstens $Cu/\sqrt H$, weil die zusätzliche Änderung von $r_A$ höchstens $C/L$ kostet. Die obere und untere Schranke für $r_A$ sind fest positiv, und $|r_A-1|\le Cu$ ab dem Vergleichsstart.

Die neuen Zähler $a,b$ ab dem Vergleichsstart beginnen in null. Der Zustand und $Z_{ab}$ sind durch das Paar von Stapelpräfixen eindeutig bestimmt. Die Rekursion hat Blattwert $D=R$ und verwendet $\mathcal T D'=P_A[D']^++P_B[D']^-$ mit $[v]^+=\max(v,0)$ und $[v]^-=\min(v,0)$. Der Strich bezeichnet den Kindzustand in denselben Einheiten. Bei der Induktion benutzen wir aus den früheren Stufen nur die Vorzeichen bei ausreichendem Abstand.

## 3. Wahrscheinlichkeiten aktiver Punkte

Benutze die Gewichte $w_{00}=1$ und $w_{ab}=\pi_{ab}w_{a-1,b}+(1-\pi_{ab})w_{a,b-1}$ mit null bei fehlenden Vorgängern. Sei $0\le\pi\le1$ und

$$
 \pi>0\ \Longrightarrow\ Z\ge-C_3\rho,\qquad
 \pi<1\ \Longrightarrow\ Z\le C_3\rho                                 \tag{3}
$$

mit vorab festem $C_3$. Für feste Stapel können wir die Gewichte wie in Hilfssätze §2 als Mittelwerte binärer Gewichte auffassen. Wir beweisen alle folgenden Schranken für die größtmögliche Auswahl, die den jeweiligen Punkt bei (3) erreichen kann, unabhängig von der Wahl der binären Entscheidungen. Bei der Differenz der Gewichte gilt das entsprechend für die Randkandidaten aus Hilfssätze §2.

Für $k=a+b\le N$ und ein beliebiges Intervall $I$ gilt

$$
 \begin{aligned}
 \mathbb E\left[w_{ab}\left(1+\frac{|U_a|}{\sqrt{k+1}}\right)
                           \mathbf1_{\{Z_{ab}\in I\}}\right]
     &\le\frac{C}{\sqrt{(a+1)(b+1)}}
            \min\left(1,\frac{1+|I|}{\sqrt{k+1}}\right).
 \end{aligned}                                                       \tag{4}
$$

Für eine beliebige feste Zahl $D_0$ und $1\le K\le N$ gilt außerdem

$$
 \sum_{K\le a+b\le N}
    \mathbb E\big[\,|w_{a-1,b}-w_{a,b-1}|
                           \mathbf1_{\{|Z_{ab}|\le D_0\}}\big]
 \le C\big((K+1)^{-1/4}\log^2(K+2)+\sqrt u\big).                    \tag{5}
$$

Die Konstanten sind unabhängig von der späteren Verkleinerung der oberen Schranke für $u$ und der späteren Vergrößerung von $K$.

### 3.1 Notwendige Bedingungen auf den Stapeln

Für den ersten Stapel sei $q$ sein Startmittel und $X_l$ die Zahl der ersten $l$ Erfolge abzüglich $lq$, geteilt durch $\sigma_*$. Für den zweiten Stapel verwende $Y_l$ entsprechend mit dessen eigenem Startmittel und demselben Nenner $\sigma_*$. Es gilt exakt

$$
      U_l-U_0=\frac L{S_{\rm Start}+l}X_l,\qquad
      V_l-V_0=\frac L{T_{\rm Start}+l}Y_l .
$$

Für feste Endzähler $a,b$ teilen wir die Stapel nach ihrer Maximalhöhe bis zum jeweiligen Endzähler ein. Konkret sei $R_a$ die kleinste ganze Zahl mindestens eins mit $\max_{l\le a}|X_l|\le R_a\sqrt{a+1}$, analog $R_b$ für $Y$. Bei festen Werten dieser beiden Zahlen sind die folgenden Neigungen deterministisch. Für jeden Abschnitt auf dem ersten Stapel von $d$ bis $e\le a$ gilt

$$
   X_e-X_d=
       \frac{S_{\rm Start}+e}{L}(U_e-U_d)
                +O(R_a\sqrt{a+1}(e-d)/L).                            \tag{6}
$$

Die umgekehrte Differenz hat die gleiche Fehlergrenze. Schreibe $h=N-a-b$ und $H=h+1$. Betrachte die verschobenen Summen

$$
 \begin{aligned}
  W^+_l={}&X_l+
    C_4\left(\frac{R_a\sqrt{a+1}}L\,l
                +u\sum_{\nu=1}^l(H+a-\nu)^{-1/2}\right),
                                                 &&0\le l\le a,\\
  W^-_l={}&X_{a-l}-X_a+
    C_4\left(\frac{R_a\sqrt{a+1}}L\,l
                +u\sum_{\nu=1}^l(H+\nu-1)^{-1/2}\right),
                                                 &&0\le l\le a .
 \end{aligned}                                                       \tag{7}
$$

Auf dem zweiten Stapel benutze die gleiche Formel mit $b,Y,R_b$. Alle angefügten Inkremente sind höchstens $Cu$, weil $R_a\le C\sqrt{a+1}$ gilt.

Für eine Folge $W$ ab null bezeichne $E(W)$ die folgende Bedingung. Nach dem ersten strikten Unterschreiten von $-D_1$ beträgt jede weitere strikte Abnahme des laufenden Minimums höchstens $C_5\rho$. Wenn es zu keinem solchen Unterschreiten kommt, ist die Bedingung erfüllt. Die beiden festen Konstanten $D_1,C_5$ werden groß genug gewählt.

Für jeden aktiven Punkt $(a,b)$ ist $E(W^+)$ auf beiden Stapeln nötig. Am aktiven Vorgänger $(a,b)$ eines linken Kandidaten $(a,b+1)$ mit $|Z_{a,b+1}|\le D_0$ ist zusätzlich $E(W^-)$ auf dem ersten Stapel nötig, am rechten Kandidaten entsprechend auf dem zweiten Stapel. Dies ist genau der Blockvergleich von Hilfssätze §2. Bei einem Schritt $\nu$ auf dem ersten Stapel bleiben für die Änderung von $r_Ac$ mindestens $h+a-\nu+1$ Schritte als Nenner unter der Wurzel. Auch für die rückwärts benutzten Tests am nächsten zweiten Zug genügt dieser Nenner, da im Schritt $\nu$ die vorherige Größe $H_{\rm vor}$ noch eine Einheit größer ist als die restliche Schrittzahl und $h\ge1$ am Kandidatenvorgänger. Der Test beim Verwerfen des nächsten zweiten Zugs ergibt für $d\le l<e$ innerhalb eines ersten Blocks wie dort

$$
                W^-_{a-l}\ge W^-_{a-e}-C_5\rho ,
$$

mit fester Konstante anstelle von $C_5\rho$ nur im möglichen ersten rückwärts gelesenen Block. Der Vorwärtsvergleich verwendet einen Weg durch tatsächlich ausgewählte Vorgänger, der Rückwärtsvergleich nur die Randregel. Der mögliche erste Block bleibt oberhalb von $-D_1$. Somit sind die genannten Bedingungen notwendig, ohne einen Neustartzeitpunkt auswählen zu müssen.

### 3.2 Kontrolle großer Höhen und unabhängige Viertel

Für jeden Stapel arbeiten wir zunächst unter unabhängigen Bernoulli-Versuchen mit Parameter gleich seinem Startmittel $q$. Der Wechsel zum echten Beta-Modell für ein Wort der Länge $a$ mit $m$ Erfolgen kostet im Bereich $R_a=r$ höchstens den Faktor $\exp(Cu r^2)$. In der Tat ist der Quotient der Wortwahrscheinlichkeiten mit $\theta$ von der Beta-Verteilung am Start höchstens

$$
 \mathbb E\left[\left(\frac{\theta}{q}\right)^m
       \left(\frac{1-\theta}{1-q}\right)^{a-m}\right]
   \le \mathbb E\exp\left(
            \frac{m-aq}{q(1-q)}\,(\theta-q)\right)
   \le \exp\left(\frac{(m-aq)^2}{8S_{\rm Start}q^2(1-q)^2}\right).
$$

Die erste Schranke auf den Exponentialausdruck benutzt $\log z\le z-1$. Die letzte folgt direkt aus der Beta-Dichte. Für $M(\lambda)=\mathbb E e^{\lambda(\theta-q)}$ gibt partielle Integration $S_{\rm Start} M'(\lambda)=\lambda\mathbb E[\theta(1-\theta)e^{\lambda(\theta-q)}]$. Mit $\theta(1-\theta)\le1/4$ folgt durch Integration ab null in beide Richtungen $\log M(\lambda)\le\lambda^2/(8S_{\rm Start})$.

Wir erläutern die folgende gemeinsame Rechenregel für die Schranken auf dem ersten Stapel. Auf dem zweiten gilt sie unabhängig davon. Teile die $a$ Schritte in vier aufeinanderfolgende Stücke annähernd gleicher Länge. Lies das letzte Stück rückwärts mit umgekehrtem Vorzeichen der zentrierten Schritte, alle anderen vorwärts. In jedem Stück sind die Summen an dessen Beginn neu auf null gesetzt. Für $r\ge2$ muss bei $R_a=r$ mindestens ein Stück in dieser Leserichtung eine Teilsumme im Betrag größer als $c r\sqrt{a+1}$ besitzen. Denn der Beitrag eines Präfixes des letzten Stücks ist die Differenz zweier solcher rückwärts gebildeter Summen. Wähle $c>0$ klein genug.

Für jede der höchstens acht Möglichkeiten aus Stück und Richtung dieser Überschreitung kippen wir die Wahrscheinlichkeiten nur in dem betreffenden Stück, nur bis zum ersten Überschreiten. Genauer sei $Y$ der jeweilige zentrierte, durch $\sigma_*$ geteilte Schritt mit dem Vorzeichen der betrachteten Richtung. Ersetze seinen Wahrscheinlichkeitsfaktor bis dahin durch den mit $e^{\lambda Y}/\mathbb E e^{\lambda Y}$ multiplizierten Faktor, mit $\lambda=c_1 r/\sqrt{a+1}$. Die Wahl $c_1>0$ sei fest und klein. Dann sind die beiden Erfolgswahrscheinlichkeiten vor und nach dem Stopp von null und eins getrennt. Ihre Änderung ist höchstens $Cr/\sqrt{a+1}$. Auf dem Ereignis der betreffenden Überschreitung ist das Verhältnis der ursprünglichen zur gekippten Wortwahrscheinlichkeit höchstens

$$
          \exp\big(-c_1 c r^2+C c_1^2r^2\big)\le e^{-c_2 r^2}.
$$

Denn der Logarithmus der Normierung pro Schritt ist höchstens $C\lambda^2$, da $Y$ unter dem Ausgangsmaß zentriert und beschränkt ist. Die Kippung endet spätestens nach $a$ Schritten. Die übrigen drei Stücke bleiben unter diesem Maß unabhängig vom betreffenden Stück und voneinander. Im Fall $r=1$ ist keine Kippung nötig.

Damit gilt für alle Ereignisse, die wir bei festem $r$ fordern, nach Verkleinerung der oberen Schranke für $u$ folgende Regel. Wir dürfen die Bedingung $R_a=r$ weglassen, in (7) aber weiterhin die feste Zahl $r$ einsetzen, wenn wir die Wahrscheinlichkeit unter den angegebenen Maßen mit dem gemeinsamen Faktor $Ce^{-c_3 r^2}$ abschätzen und höchstens acht Möglichkeiten addieren. Insbesondere können beliebige feste Polynomfaktoren in $r$ später summiert werden. Bei kleinen Längen unter acht sind alle betreffenden Schranken durch Vergrößerung der Konstanten erfüllt.

### 3.3 Überleben im ersten und letzten Viertel

Wir beweisen unter jedem Maß aus §3.2 für das erste Viertel

$$
             \Pr(E(W^+)\text{ bis dahin})\le
                        C(1+r)/\sqrt{a+1}
$$

und für das rückwärts gelesene letzte Viertel

$$
             \Pr(E(W^-)\text{ bis dahin})\le
                  \frac{C(1+r)}{\sqrt{a+1}}
                      \left(1+\frac aH\right)^\eta .                 \tag{8}
$$

Hier und im Folgenden kann $\eta=1/16$ fest gewählt werden. Dafür wird nur die obere Schranke für $u$ verkleinert. Beide Bedingungen hängen allein von ihrem eigenen Viertel ab.

Betrachte zunächst die Wahrscheinlichkeit, dass ab beliebiger Stoppzeit in dem betrachteten Viertel noch $d$ Schritte oberhalb des augenblicklichen Wertes abzüglich $J\ge0$ bleiben. Die konditionalen Bernoulli-Wahrscheinlichkeiten unter den Maßen aus §3.2 sind beschränkt und ändern sich gegenüber dem zentrierten Maß höchstens um $Cr/\sqrt{a+1}$. Für eine obere Schranke der Überlebenswahrscheinlichkeit dürfen wir den günstigen Schritt durchgehend mit der größeren Wahrscheinlichkeit gemäß dieser Schranke wählen, gedeckelt durch eine feste Zahl unter eins, die sämtliche tatsächlichen Wahrscheinlichkeiten übersteigt. Dies folgt durch Kopplung mit unabhängigen gleichverteilten Zahlen. Der dadurch erhaltene Vergleichsweg hat nichtnegativen Drift, Varianz mindestens einer festen positiven Zahl und beschränkte Inkremente. Im Schritt $l$ nach dem Neustart ist sein Drift höchstens

$$
       d_l=C_6(1+r)/\sqrt{a+1}+C_6 u/\sqrt{H+l-1}.
$$

Der zweite Summand wird im Vorwärtsfall nicht benötigt, weil dort alle Nenner in (7) im ersten Viertel mindestens $c\sqrt{a+1}$ betragen. Im Rückwärtsfall vergrößert ein späterer Neustart die Nenner.

Schreibe $q_m$ für die Überlebenswahrscheinlichkeit des Vergleichswegs bis zur Zeit $m$ ab null über $-J$. Dann gilt für $m\ge1$

$$
             q_m\le\frac{C}{\sqrt m}
                \left(1+J+\sum_{l=1}^m d_l q_{l-1}\right).          \tag{9}
$$

Zum Beweis reicht $J\le\sqrt m$. Stoppe vorzeitig beim ersten unteren Austritt oder beim Überschreiten von $\sqrt m$. Addiere $J$ zur Höhe, so dass vor dem Stopp der bedingte Zuwachs ihres Quadrats mindestens eine feste positive Konstante ist. Das Endmittel dieser verschobenen Höhe ist höchstens $J+\sum_{l\le m} d_l q_{l-1}$, der Endwert selbst liegt in $[-C,2\sqrt m+C]$. Mitteln des Produkts der Abstände zu den beiden Grenzen beschränkt sein zweites Moment durch $C\sqrt m(1+J+\sum d_l q_{l-1})$. Damit folgt (9) aus der Wahrscheinlichkeit des oberen Austritts durch das erste Moment und der Wahrscheinlichkeit des Erreichens der Zeit $m$ durch das zweite Moment.

Wende (9) nur bis zur kleineren der Zeiten $d$ und $\max(1,\lfloor (a+1)/(1+r)^2\rfloor)$ an. Bis dahin ist

$$
        \sum_{l=1}^m d_l/\sqrt l
             \le C+C u\log(1+a/H),
$$

im Vorwärtsfall sogar durch $C$ beschränkt. Durch fortgesetztes Einsetzen von (9) wächst die Klammer rechts in (9) höchstens wie $(1+J)\exp(C\sum_{l\le m} d_l/\sqrt l)$. Die Überlebenswahrscheinlichkeit nimmt mit der Zeit ab. Daher ist die Wahrscheinlichkeit des gewünschten Abschnitts von Länge $d$ höchstens

$$
         \frac{C(1+J)(1+r)}{\sqrt{d+1}}
             \left(1+\frac aH\right)^\eta,                           \tag{10}
$$

mit entfallendem letzten Faktor im Vorwärtsfall. Dies gilt auch bei beliebigem Neustart innerhalb des Stücks.

Zum Übergang auf $E(W)$ beobachten wir, dass an jeder Rekordzeit nach dem Unterschreiten von $-D_1$ der nächste mögliche Abwärtsschritt mit Wahrscheinlichkeit mindestens $c>0$ eine Abnahme größer als $C_5\rho$ ergibt. Dies gilt für genügend kleine feste $\rho,u$ unter sämtlichen angegebenen Maßen, auch nach Kippung und auch rückwärts gelesen. Bei genau $q$ weiteren Abnahmen bis zum Ende des Viertels, sämtlich klein, zerfällt die Zeit in höchstens $q+2$ Abschnitte. Sie reichen bis zum ersten Unterschreiten von $-D_1$, von dort jeweils bis zur nächsten strikten Abnahme und vom letzten Tiefstand bis zum Ende. Die Wahrscheinlichkeit von mindestens $q$ solchen aufeinanderfolgenden kleinen Abnahmen ist höchstens $(1-c)^q$ durch sukzessives Bedingen an den Rekordzeiten.

Mindestens ein Abschnitt hat Länge mindestens der Viertellänge geteilt durch $q+2$. Falls $-D_1$ gar nicht unterschritten wird, reicht bereits (10). Andernfalls verwende am Beginn des langen Abschnittes (10) mit $J=D_1$ beim ersten Abschnitt und mit $J=0$ sonst, für die benötigte Länge abzüglich höchstens eines Schrittes. Das kostet höchstens einen zusätzlichen Faktor $C\sqrt{q+2}$ gegenüber (8). Für die kleinen Abnahmen davor und danach behält man durch Bedingen an den betreffenden Stoppzeiten den Faktor $(1-c)^{\max(0,q-1)}$. Die Abnahme direkt am Ende des langen Abschnitts wird dabei nicht mitgezählt. Bei einem letzten, noch nicht abgeschlossenen Abschnitt genügt die entsprechende Überlebensbedingung. Die $q+2$ möglichen Positionen des langen Abschnitts und alle $q\ge0$ sind mit diesen Faktoren summierbar. Dies beweist (8) und die Vorwärtsschranke.

Wir halten außerdem die folgende einfache Folgerung für volle Stapellängen fest. Unter dem unabhängigen Maß mit Parameter $q$ am Stapelstart ist für festes $r$ die Wahrscheinlichkeit von $E(W^\pm)$ und mehr als $J$ weiteren Abnahmen nach dem ersten Unterschreiten höchstens $(1-c)^{\lfloor J\rfloor}$. Für die Anwendung auf die volle Länge genügt die folgende Abschätzung ohne Wechsel der Leserichtung im gekippten Maß. Unter dem unabhängigen Maß ist zugleich $\Pr(R_a=r)\le C e^{-c r^2}$ nach §3.2. Das geometrische Mittel dieser beiden Schranken, multipliziert mit $\exp(Cu r^2)$ für das Beta-Modell, gibt

$$
 \Pr_{\rm Beta}\big(R_a=r,\ E(W^\pm),\
         \text{mehr als }J\text{ weitere Abnahmen}\big)
                 \le C e^{-c_7(r^2+J)} .                             \tag{11}
$$

Für (11) wird also die Kippung auf einem möglicherweise umgekehrt gelesenen Stück nicht gebraucht. Im komplementären Fall bleibt die gesamte Folge auf $E(W^\pm)$ oberhalb von $-C(1+J)$, wegen des beschränkten ersten Überschreitens und der Größe der weiteren Abnahmen.

### 3.4 Endhöhen und Beweis von (4)

Bei festgehaltenen Ergebnissen außerhalb eines der beiden mittleren Viertel, das nicht für die Kippung benutzt wird, bleibt in diesem Viertel die ursprüngliche unabhängige Bernoulli-Verteilung erhalten. Die Wahrscheinlichkeit, dass $U_a$ in einem gegebenen Intervall $I$ liegt, beträgt daher höchstens $C(1+|I|)/\sqrt{a+1}$ nach der maximalen Binomialmasse und der festen Skalierung in §3.1. Die gleiche Schranke gilt für $Z_{ab}$ bei festem zweitem Stapel. Denn als Funktion von $U_a$ hat $U_a-V_b+r_A c$ die Steigung $1+O(\sqrt H\,u/L)$, also mindestens $1/2$. Für die Variation des zweiten Stapels bei festem ersten ist die Steigung genau $-1$.

Für (4) verwenden wir nur das Vorwärtsüberleben in den beiden ersten Vierteln, dann für den längeren Stapel ein unverändertes mittleres Viertel, falls die Intervallschranke benötigt wird. Die Faktoren $1+R_a$, $1+R_b$ und der Zusatz $1+|U_a|/\sqrt{k+1}\le C(1+R_a)$ sind wegen der Gaußfaktoren aus §3.2 summierbar. Das beweist (4). Insbesondere folgt für jede Schicht die beschränkte Summe der erwarteten Gewichte. Außerdem gilt bei $H=N-k+1$ für jede feste Konstante $c'>0$ per Zerlegung in Intervalle der Größe $\sqrt H$

$$
 \sum_{a+b=k}\mathbb E\left[
       w_{ab}\left(1+\frac{|U_a|}{\sqrt{k+1}}\right)e^{-c' Z_{ab}^2/H}
                       \right]
       \le C\min\left(1,\frac{\sqrt H}{\sqrt{k+1}}\right).            \tag{12}
$$

Die Zerlegung ist summierbar wegen des Gaußfaktors. Für ein festes Intervall gilt entsprechend die Schranke $C/\sqrt{k+1}$.

## 4. Die Randsumme

Wir beweisen (5) für den linken Rand. Es genügt, über aktive Vorgänger $(a,b)$ mit $a+b=k$, $K-1\le k<N$ zu summieren, für die der Kandidat $(a,b+1)$ die Bedingung $|Z_{a,b+1}|\le D_0$ erfüllen kann. Dann ist auch $|Z_{ab}|\le C$, weil die Schritte beschränkt sind. $E(W^+)$ ist auf beiden Stapeln und $E(W^-)$ auf dem ersten notwendig. Die Abkürzungen $h=N-k,\ H=h+1$ beziehen sich hier auf den Vorgänger.

### 4.1 Zusätzliche Endwertbedingungen

Schreibe $r=R_a$ und $r'=R_b$ und setze

$$
        J_k=\log(k+2)+\frac{u k}{\sqrt{N+1}},\qquad
        I_a=\log(a+2)+\frac{u a}{\sqrt{H+a}} .
$$

Bis auf einen Fehler $C(k+2)^{-10}$ je Punkt dürfen wir auf beiden Stapeln in allen notwendigen Richtungen nach (11) höchstens $C_8\log(k+2)$ weitere kleine Abnahmen zulassen. Dann gilt

$$
 \begin{aligned}
      |U_a-U_0|+|X_a|
          &\le C(1+r)\left(\log(k+2)+\frac{u a}{\sqrt{H+a}}\right),\\
      |V_b-V_0|+|Y_b|&\le C(1+r)J_k .                               \tag{13}
 \end{aligned}
$$

In der Tat ergeben an der Endstelle des ersten Stapels die beiden Richtungen von (7) eine untere und eine obere Schranke. Die Neigungen summieren sich zu höchstens $C(1+r)u a/\sqrt{H+a}$, da $H+a\le n+1$. Weiter ist $a/\sqrt{H+a}\le k/\sqrt{H+k}=k/\sqrt{N+1}$. Auf den $k$ Schritten vom Start bis zum Vorgänger beträgt die Änderung von $r_Ac$ insgesamt höchstens $Cu k/\sqrt{N+1}$. Wegen des beschränkten Anfangs- und Endabstands gilt daher die zweite Zeile.

Auf dem ersten Stapel wird in einer der folgenden Rechnungen eine verfeinerte Version benötigt. Außer mit Wahrscheinlichkeit $C e^{-c r^2}(a+2)^{-10}$ auf diesem Stapel allein dürfen wir bei $R_a=r$ die Zahl der weiteren Abnahmen in beiden Richtungen durch $C_8\log(a+2)$ beschränken. Dann gilt

$$
                         |X_a|\le C(1+r)I_a .                         \tag{14}
$$

Der genannte Fehler darf als reines Ereignis auf dem ersten Stapel benutzt werden. Dazu setzt man in (7) die festen Zähler $a,b$ ein und verwendet (11) für jede Richtung.

Für den zweiten Stapel liefert das Vorwärtsüberleben in (7) mit der zuerst genannten logarithmischen Beschränkung über die volle Länge auch $Y_l\ge-C(1+r')J_k$ für jedes $l\le b$. Zusammen mit (13) folgt

$$
         Y_{b-l}-Y_b\ge -C(1+r+r')J_k
                       \quad(0\le l\le b).                            \tag{15}
$$

Im letzten Viertel des zweiten Stapels kostet diese Bedingung bei den Maßen aus §3.2 nach (10) ohne die Neigung aus (7) höchstens $C(1+r+r')^2 J_k/\sqrt{b+1}$. Hier wird der letzte Faktor in (10) nicht benötigt, da nur der konstante Anteil der Driftschranke vorliegt.

### 4.2 Summation

Zuerst sei $b\ge k/2$. Halte den ersten Stapel mit $R_a=r$ und der ersten Zeile von (13) fest. Auf dem zweiten Stapel schätzen wir die gemeinsame Wahrscheinlichkeit der zweiten Zeile von (13), der notwendigen Überlebensbedingungen und $|Z_{ab}|\le C$, nach Ausschluss des allgemeinen Ausnahmefehlers aus §4.1. Diese Wahrscheinlichkeit ist höchstens

$$
                     C(1+r)^2 J_k/(b+1)^{3/2}.                       \tag{16}
$$

Das folgt aus dem Vorwärtsüberleben in seinem ersten Viertel, (15) im letzten Viertel und der Bedingung $|Z_{ab}|\le C$ in einem unveränderten mittleren Viertel. Die Faktoren mit $r'$ wurden nach §3.2 summiert. Wir haben hier nur notwendige Bedingungen auf dem zweiten Stapel verwendet, mit der ersten Höhe festgehalten.

Auf dem ersten Stapel gilt für die beiden äußeren Viertel nach (8) der Faktor $C(1+r)^2(1+a/H)^\eta/(a+1)$. Hinzu kommt für (14) ein Faktor $C(1+r)I_a/\sqrt{a+1}$ vom mittleren Viertel. Der Fall, dass die verschärfte Beschränkung der Zahl der Abnahmen für (14) nicht gilt, kostet bereits $C e^{-c r^2}(a+2)^{-10}$ und kann ebenfalls mit (16) kombiniert werden. Nach Summation über $r$ ergibt sich daher für den Punkt, abgesehen von dem genannten allgemeinen Fehler $C(k+2)^{-10}$, höchstens

$$
           C\left(1+\frac aH\right)^\eta
                 \frac{I_a}{(a+1)^{3/2}}\,
                 \frac{J_k}{(b+1)^{3/2}} .                           \tag{17}
$$

Die Summe über $a\le k/2$ ist höchstens

$$
                C\left(\frac{N+1}{H}\right)^{2\eta}
                                    \frac{J_k}{(k+1)^{3/2}} .         \tag{18}
$$

Denn die Reihe der logarithmischen Anteile von $I_a/(a+1)^{3/2}$ ist summierbar. Der Rest kostet bis $k$ höchstens $Cu(1+\log(1+k/H))$ durch Aufteilung bei $H$. Diese Klammer ist durch $C_\eta(1+k/H)^\eta$ beschränkt.

Für $a\ge k/2$ fordern wir auf dem ersten Stapel das Überleben in beiden äußeren Vierteln sowie bei festem zweiten Stapel das beschränkte Intervall von $Z_{ab}$ in einem mittleren Viertel. Auf dem zweiten Stapel genügt das Vorwärtsüberleben im ersten Viertel mit oder ohne die Bedingung (15) im letzten Viertel. Nach Summation über beide Höhenklassen ergibt dies für den Punkt höchstens

$$
        \frac{C(1+a/H)^\eta}{(a+1)^{3/2}}
           \min\left(\frac1{\sqrt{b+1}},\frac{J_k}{b+1}\right).
$$

Die Orientierung der bedingten Intervallschranke ist zulässig, weil (15) bei festgelegten Klassen eine reine Bedingung auf dem zweiten Stapel ist. Das geometrische Mittel der beiden Schranken im Minimum und Summieren über $b\le k/2$ liefern für diese Hälfte der Schicht höchstens

$$
               C\left(\frac{N+1}{H}\right)^\eta
                                    \frac{\sqrt{J_k}}{(k+1)^{5/4}} . \tag{19}
$$

Nun summiere (18) und (19) über $K-1\le k<N$. Bis $k=N/2$ sind die Klammern beschränkt. Für $k>N/2$ ist für jede feste Potenz $\lambda<1$ die Summe der Faktoren $((N+1)/H)^\lambda$ höchstens $C_\lambda N$. Die logarithmischen Teile kosten so höchstens $C(K+1)^{-1/4}\log^2(K+2)$. Die übrigen Teile kosten höchstens $Cu$ und $C\sqrt u$, denn die ungewichteten Summanden sind durch $Cu/\sqrt{(N+1)(k+1)}$ und $C\sqrt u/((N+1)^{1/4}(k+1)^{3/4})$ beschränkt. Der allgemeine Ausnahmefehler ist mit höchstens $k+1$ Punkten je Schicht ebenfalls enthalten. Für den rechten Rand laufen die Stapelrollen umgekehrt. Die Verschiebung $r_Ac$ braucht in beiden Fällen nur ihre Schrittgrenze, und die monotonen Endwertabbildungen beider Stapel wurden bereits in §3.4 geprüft. Damit ist (5) bewiesen.

## 5. Die zeitabhängige Vergleichsfunktion

Wir verwenden in diesem Abschnitt die stationäre Lösung $Q_{\alpha,\beta}$ aus Leiter für das feste Mittel $p_*$ und den standardisierten Schritt $\zeta=(\xi-p_*)/\sigma_*$. Die Faktoren sind $\alpha=L/(S+1)$ und $\beta=L/(T+1)$ am jeweils betrachteten Gitterpunkt. Für die positive Halbachse sei $m_+=\beta/\alpha$, für die negative $m_-=\alpha/\beta$. Setze

$$
                 K(z)=Q_{\alpha,\beta}(z)-m_{\operatorname{sgn}z} z .
$$

Die Funktion $K(z)$ mit Argument ist von der später verwendeten Anzahl $K$ erster Schichten zu unterscheiden.

### 5.1 Mittelung und konstante Abschnitte

Für die vierfache Verschiebung $\xi_0$ nutzen wir die Faltungsidentität für eine einzelne Resthöhe aus Hilfssätze §3. Für unabhängige $B_i$ mit Dichte $\Pr(H_->r)/\ell_-$ auf $r\ge0$ gelte $\xi_0=\alpha(B_1-B_2)+\beta(B_3-B_4)$. Hier sind $H_-,H_+$ die Leiterhöhen zum festen homogenen Schritt aus Leiter §2 und $\ell_\pm=\mathbb E H_\pm$. Bei Parameterwechsel am nächsten Schritt lassen sich die Verschiebungen auf einen Abstand von höchstens $C/L$ koppeln.

Auf jeder der beiden Halbgeraden außerhalb eines festen Intervalls gilt

$$
 \begin{aligned}
   \mathbb E_{\xi_0} K(Z+\xi_0)&=d_\pm,\\
   d_+&=\beta\frac{\mathbb E H_-^2}{2\ell_-}
         -\frac{\beta^2}{\alpha}\frac{\mathbb E H_+^2}{2\ell_+},
      & d_-&=-d_+(\beta,\alpha).
 \end{aligned}                                                       \tag{20}
$$

Zum Beweis mittle die Formel Leiter (10) für $Q_{\alpha,\beta}(Z+\xi_0)$ bei großem positivem $Z$ zunächst über $B_2$. Nach der Faltungsidentität in Hilfssätze §3 wird der Ausdruck zu

$$
  \frac1{\alpha\ell_+}
    \int_0^{Z+\alpha B_1+\beta(B_3-B_4)}
                         \mathbb E\min(\beta H_+,v)\,dv .
$$

Oberhalb sämtlicher möglichen $\beta H_+$ ist das Integral die obere Grenze mal $\beta\ell_+$ abzüglich $\beta^2\mathbb E H_+^2/2$. Es gilt $\mathbb E B_1=\mathbb E H_-^2/(2\ell_-)$. Nach Mittelung folgt (20), auf der anderen Seite durch Spiegelung. Die Werte $d_\pm$ sind beschränkt und Lipschitz in beiden Parametern. Mit $d_0=d_+(1,1)$ gilt $d_\pm=\pm d_0+O(u)$. Nach einer Vereinfachung aus der unabhängigen Gegenprüfung ist sogar

$$
             d_0=-\frac{\mathbb E\zeta^3}{3}
                  =\frac{2p_*-1}{3\sigma_*}.
$$

Tatsächlich liefert die Wiener-Hopf-Identität Leiter (5) bei Zeitgewicht eins auf $z^2$ und $z^3$, ausgewertet an null, zuerst $2\ell_+\ell_-=1$ und dann $-\mathbb E\zeta^3=3(\ell_+\mathbb E H_-^2-\ell_-\mathbb E H_+^2)$.

Weiter ist $K(z)$ gleichmäßig beschränkt. Es ist gleichmäßig Lipschitz in $z$ nach Leiter §3 und daher im Betrag höchstens eine Konstante über dem gemittelten Wert bei beschränkter Verschiebung. Für große Argumente ergibt sich die Schranke damit aus (20), im kompakten Rest direkt aus der Lipschitzschranke und $K(0)=0$. Für spätere Vergleiche brauchen wir

$$
   \sup_{|q|\le C_7}|K(z+q)-K(z)|
          \le C\left(u+\frac{\log(2+|z|)}{\sqrt{1+|z|}}\right) .      \tag{21}
$$

Dies gilt für jedes feste $C_7$ nach Leiter (2), (3). Der Rest $e_{\alpha,\beta}$ ist im Betrag $O(u)$ und auf jeder Halbseite bleibt sonst ein beschränktes Vielfaches von $C_{p_*}(z/\nu)-z/\nu$ mit $\nu=\alpha$ bzw. $\beta$.

### 5.2 Ein Zusatz, der den Blattwert trifft

Wähle $H_0$ eine genügend große feste Zahl, $J=h+H_0$ und

$$
 E_J(z)=2\int_{|z|/\sqrt J}^\infty\frac{e^{-t^2/2}}{\sqrt{2\pi}}\,dt,
 \qquad
 b_J=\frac1{1+d_0\sqrt{2/\pi}/\sqrt J}.
$$

Auf jeder offenen Halbseite gilt $\partial_J E_J=\tfrac12\partial_z^2 E_J$. Die $j$-te Raum- und $l$-te Zeitableitung ist dort $O_{j,l}(J^{-j/2-l}e^{-c' z^2/J})$, einschließlich der einseitigen Grenzen. Für eine beschränkte Verschiebung $q$ schreiben wir

$$
 \begin{aligned}
    z&=Z+q,\qquad v=\frac z{r_A\sqrt H},\\
    F_q&=R+q+r_A\sqrt H\,P_{\operatorname{sgn}z}(v),\\
    A_q&= F_q+C_* b_J\{K(z)+d_{\operatorname{sgn}z}(E_J(z)-1)\}.
 \end{aligned}                                                       \tag{22}
$$

Die Parameter der analytischen Funktionen $P_\pm$ sind $(x,y,w)$ wie in §2. Der von $r_A,q$ unabhängige Faktor $C_*=(y/x)(1+P_+'(0))$ ist $1+O(u)$ und ändert sich pro Schritt um $O(1/L)$. An null werden die Ausdrücke stetig fortgesetzt. $\xi_0$ als Verschiebung und sein gekoppeltes Kind liegen in einem festen Bereich $|q|\le C_7$. Die Testwerte sind gleichmäßig Lipschitz in $q$, weil alle Steigungen in (22) beschränkt sind, auch über die Verbindung an null.

Der Grund für den Faktor $b_J$ ist die folgende Rechnung im Zentrum. Für jeden festen Bereich von $|z|$ ist nach der Flussbedingung in Konvergenz

$$
 \begin{aligned}
 F_q&=C_*m_{\operatorname{sgn}z}z
                      +O\big((1/L+u/\sqrt H)|z|\big),\\
 A_q&=C_* b_J Q_{\alpha,\beta}(z)+
              O\big((1/L+u/\sqrt H+J^{-3/2})|z|\big).
 \end{aligned}                                                       \tag{23}
$$

Denn $F_q(0)=0$ als Funktion von $z$, die einseitigen Steigungen sind $1+P_\pm'(0)=C_*m_\pm+O(1/L)$, und die zweite Ableitung ist $O(u/\sqrt H)$. Auf der positiven wie der negativen Seite gilt dort

$$
      d_{\operatorname{sgn}z}(E_J(z)-1)
        =-d_0\sqrt{2/\pi}\,z/\sqrt J+
                     O\big((u/\sqrt J+J^{-3/2})|z|\big).
$$

Somit hebt $1-b_J=b_Jd_0\sqrt{2/\pi}/\sqrt J$ den linearen Hauptterm genau auf, bis auf $m_\pm-1=O(u)$.

Für alle $z$ hat $A_q$ das Vorzeichen von $z$ mit $|A_q|\ge c_8|z|$. Für große $|z|$ folgt das aus $F_q=z+O(u|z|)$ und der beschränkten Klammer. Der nötige feste Bereich kann vor $H_0$ gewählt werden, da $b_J$ für alle hinreichend großen $H_0$ beschränkt ist. Im verbleibenden Bereich benutze (23). Für die untere Schranke für $Q_{\alpha,\beta}$ genügt nach der unabhängigen Gegenprüfung direkt die Minimumformel Leiter (10). Bei $z\ge0$ gilt
$\min(\alpha,\beta) C_{p_*}(z/\alpha)\le Q_{\alpha,\beta}(z)\le\max(\alpha,\beta) C_{p_*}(z/\alpha)$, bei $z<0$ die gespiegelte Aussage. Dazu kommt die untere Steigungsschranke aus Leiter (2). Wähle $H_0$ genügend groß und die obere Schranke für $u$ danach klein genug.

Wir stellen den ungemittelten Wert $A_0$ und die drei Mittelwerte

$$
 \bar A=\mathbb E_{\xi_0}A_{\xi_0},\quad
 \bar A^+=\mathbb E_{\xi_0}[A_{\xi_0}]^+,\quad
 \bar A^-=\mathbb E_{\xi_0}[A_{\xi_0}]^-
$$

einander gegenüber. Es gilt für ein festes $D_0$

$$
     \bar A^+-[\bar A]^+=[\bar A]^--\bar A^-=J_0,\qquad
                  0\le J_0\le C\mathbf1_{\{|Z|\le D_0\}} .         \tag{24}
$$

Außerhalb des Trägers der Verschiebung haben alle $A_{\xi_0}$ das gleiche Vorzeichen, und im übrigen Gebiet sind sie beschränkt. Dies beweist (24) mit der Konvexität des positiven Teils. Außerdem hat $\bar A$ bei $|Z|\ge\rho$ das Vorzeichen von $Z$, sofern $u$ klein genug ist. Es genügt, den beschränkten Bereich zu betrachten. Bei festem Argument $z$ stimmt (22) dort bis auf $O(u)$ mit der folgenden ungeraden Funktion überein,

$$
 z+b_J\{C_{p_*}(z)-z+\operatorname{sgn}(z)d_0(E_J(z)-1)\}.
$$

Wegen der unteren Steigungsschranke für $C_{p_*}$ und $b_J=1+O(J^{-1/2})$ hat diese Funktion für großes $H_0$ Steigung mindestens einer positiven Konstanten. Die Mittelung der Verschiebung ist symmetrisch. Das beweist die behauptete Vorzeichenordnung.

Wir benötigen noch die Fehler beim Wechsel der Testfunktion und am Blatt. Es gilt

$$
 \begin{aligned}
    |\bar A-A_0|&\le C\left(u+\frac{\log(2+|Z|)}{\sqrt{1+|Z|}}
                          +J^{-1/2}\right),\\
    |\bar A-R|_{h=0}&\le C\big(u+e^{-c' Z^2}\big).
 \end{aligned}                                                       \tag{25}
$$

In der ersten Zeile verwendet man (21), den Mittelwert null der Verschiebung für den linearen Teil von $F_q$, die Steigung $1+O(u)$ von $F_q$ und die Steigung $O(J^{-1/2})$ des mit $d_{\operatorname{sgn}z}$ multiplizierten Terms. Für große $|Z|$ folgt die zweite Zeile am Blatt aus (20). Von der gemittelten Klammer in (22) bleibt exakt $d_{\operatorname{sgn}Z}\mathbb E_{\xi_0} E_{H_0}(Z+\xi_0)$ übrig. Auf dem festen Restgebiet genügt die Beschränktheit.

## 6. Austauschfehler

Die zu zeigenden Schranken für $h\ge1$ lauten mit einer festen positiven Gaußkonstante $c'$ und $J=h+H_0$ wie in §5

$$
 \begin{aligned}
 |\mathcal T A_0'-A_0|&\le C(u+J^{-3/2}),\\
 |P_A\bar A^{+\prime}+P_B\bar A^{-\prime}-\bar A|
   &\le C\left\{
       \frac1L+
       \left(\frac uH+J^{-3/2}\right)e^{-c' Z^2/H}
           +\left(\frac u{\sqrt H}+\frac{|U|}L\right)
                                      \mathbf1_{\{|Z|\le D_3\}}\right\}.
 \end{aligned}                                                       \tag{26}
$$

Hier bezeichnet der Strich das Kind und $D_3$ eine genügend große feste Zahl. Alle Konstanten dürfen von dem bereits fest gewählten $H_0$ abhängen.

### 6.1 Zentrum

Für festes $|Z|\le D_3$ und feste Verschiebung benutze (23) am Punkt und an den Kindern. Die stationäre Gleichung von Leiter gilt für eingefrorene Faktoren und homogene Schritte mit Parameter $p_*$. Die wirklichen Schritte in den Höhen haben für den ersten Arm Änderungen in den Argumenten und den Wahrscheinlichkeiten von höchstens $C|U|/L$ gegenüber diesem Modell. Für den zweiten Arm sind sie höchstens $C|V|/L$. Im Zentrum ist $|V|\le |U|+C(1+u\sqrt H)$. Die Verschiebung $r_Ac$ ändert sich um höchstens $Cu/\sqrt H$. Änderungen von $\alpha,\beta,C_*$ kosten $O(1/L)$ auf beschränkten Argumenten und die Änderung von $b_J$ höchstens $C J^{-3/2}$. Die Lipschitzschranken für $Q_{\alpha,\beta}$ und beide Vorzeichenteile liefern also Fehler

$$
                C(1/L+|U|/L+u/\sqrt H+J^{-3/2}).
$$

Dies gilt sowohl bei $q=0$ als auch für alle benötigten festen Verschiebungen. Bei der Mittelung kommt für den Wechsel der Verschiebung vom Eltern- zum Kindzustand höchstens $C/L$ hinzu. Es gilt allgemein $|U|\le Cn$ ab dem Vergleichsstart. Dies beweist beide Schranken im Zentrum.

### 6.2 Glatter Anteil außerhalb

Wähle $D_3$ groß genug, dass alle benötigten Verschiebungen am Punkt und an den Kindern außerhalb des Zentrums auf derselben Halbseite liegen und (20) dort gilt. Es wird nur der zu dieser Seite gehörende Arm gemittelt. Wir zeigen für jede feste Verschiebung

$$
       |\mathbb E F_q'-F_q|
               \le C\left(\frac1L+\frac uH e^{-c' Z^2/H}\right).     \tag{27}
$$

Zunächst friere $r=r_A$ auch am Kind ein. Betrachte $F_q$ als Funktion der unabhängigen Variablen $S,T,H,R$ und des vorläufig festen $r$. Für den ersten bzw. zweiten Arm sei $S_e=S$ bzw. $T$ und $c_e=L/S_e$. Die exakte glatte Gleichung aus Konvergenz gibt nach Skalierung des Höhenarguments durch $r$

$$
          (\partial_H-\partial_{S_e}
                      -\tfrac12 r^2 c_e^2\partial_R^2)F_q=0.
$$

Die wahre Höhenänderung hat Mittel null und zweites Moment $[L/(S_e+1)]^2\sigma(p_e)^2/\sigma_*^2$ mit dem jeweiligen Mittel $p_e$. Die Differenz von $r^2 c_e^2$ ist höchstens $C(1/L+|R|/L)$, wegen $|p_B-p_A|=\sigma_* |R|/L$. Der Faktor $\partial_R^2F_q$ ist höchstens $C u e^{-c' Z^2/H}/\sqrt H$. Da $|R|\le|Z|+Cu\sqrt H$, kostet der Varianzunterschied also höchstens $C/L$.

Der Fehler aus den übrigen Taylorresten folgt aus den Ableitungen der analytischen Lösung. Genauer gilt mit $\mathcal D=-\partial_H+\partial_{S_e}$, jeweils bis auf einen Faktor $C e^{-c' Z^2/H}$,

$$
 \begin{aligned}
 |\partial_R^3 F_q|&\le u/H,\\
 |\mathcal D\partial_R^2 F_q|&\le u/H^{3/2}+1/(L\sqrt H),\\
 |\mathcal D^2 F_q|&\le u/H^{3/2}+1/(L\sqrt H)+\sqrt H/L^2 .
 \end{aligned}
$$

Man differenziert dabei $r\sqrt H P_\pm((R+q)/(r\sqrt H)+B)$. Eine Parameterableitung an $P_\pm$ kann den Faktor $u$ verlieren, trägt dafür $1/L$ bei. Potenzen des Höhenarguments werden durch Verkleinern der positiven Gaußkonstante absorbiert. Da alle Änderungen von $R$ beschränkt sind und $H-1\ge H/2$ gilt, sind die Schranken auf den benötigten Segmenten gleichmäßig. Die Halbseite bleibt wegen der Wahl von $D_3$ auch auf den Segmenten erhalten. Man entwickelt zuerst in der Höhe bei den Kindparametern bis zur zweiten Ordnung, mittelt mit dem exakten ersten und zweiten Moment und entwickelt an festem $R$ in den Parametern. Damit ist (27) bei festem $r$ gezeigt.

Beim ersten Arm ändert sich jedoch $r_A$ am Kind. Seine Änderung ist $O(1/L)$ mit bedingtem Mittel $O(1/L^2)$ durch das Martingalmittel und die glatte Funktion $\sigma$. An festen Kindparametern sind $\partial_r F_q$ und $\partial_r^2 F_q$ höchstens $Cu\sqrt H$ im Betrag, $\partial_R\partial_r F_q$ höchstens $Cu$. Entwickle deshalb in $r$ bis zur ersten Ordnung und ersetze bei der ersten Ableitung das Kindargument durch das bisherige $R$. Die Kosten sind insgesamt $O(u\sqrt H/L^2+u/L)$, wie in (27) zulässig. Beim zweiten Arm bleibt $r_A$ fest. Damit ist (27) vollständig bewiesen.

### 6.3 Diskrete Korrektur außerhalb

Für $q=0$ genügt die erste Schranke in (26). Bei festen Parametern ist $K(z)$ außerhalb des Zentrums für den jeweiligen homogenen Schritt harmonisch nach Leiter (1), da der abgezogene Anteil dort linear ist. Die Abweichung der echten Argumente und Wahrscheinlichkeiten kostet höchstens $Cu$, weil $|U|+|V|\le C(n+1)$ gilt, die Verschiebung sich um höchstens $Cu/\sqrt H$ ändert und $K$ gleichmäßig beschränkt und Lipschitz ist. Der Parameterwechsel in $K$ kostet höchstens $C(1+|z|)/L$ nach Leiter §3, ebenfalls $O(u)$. Die Vorfaktoren ändern sich um höchstens $C(1/L+J^{-3/2})$. Für $E_J$ dient die Wärmegleichung mit der nachfolgenden Rechnung. Das beweist die erste Zeile von (26).

Für die zweite Zeile ist außerhalb des Zentrums die gemittelte Klammer aus (22) nach (20) genau

$$
                    d_{\operatorname{sgn}Z}\,
                           \mathbb E_{\xi_0} E_J(Z+\xi_0).
$$

Die Änderung von $d_\pm$ und $C_*$ sowie die Kopplung der beiden Verschiebungen kosten höchstens $C/L$. Die Änderung von $b_J$ kostet wegen des Gaußabfalls höchstens $C J^{-3/2} e^{-c' Z^2/H}$. Schließlich gilt für festes $q$ am jeweils beteiligten Arm

$$
     |\mathbb E E_{J-1}(Z'+q)-E_J(Z+q)|
             \le C\left(\frac uH+J^{-3/2}\right)e^{-c' Z^2/H}.
$$

Denn die Änderung von $Z$ ist beschränkt, mit Mittel höchstens $Cu/\sqrt H$ im Betrag und zweitem Moment $1+O(u)$, da sämtliche seit dem Vergleichsstart beobachteten Mittel höchstens $Cu$ von $p_*$ entfernt sind. Taylorentwicklung bis zur zweiten Ordnung in der Höhe und ersten in der Zeit benutzt die Wärmegleichung und die Ableitungsschranken aus §5.2. Die Änderung der Verschiebung $r_Ac$ ist im ersten und zweiten Moment schon enthalten. Das beweist (26).

## 7. Abschluss der Induktion

Fixiere $\rho>0$ klein genug für §3 und das positive Rechteckargument in §8. Alle Schranken für die Wahrscheinlichkeitssummen gelten für hinreichend kleine feste obere Schranke von $u$. $H_0,D_0,D_3$ werden wie in §§5 und 6 festgehalten. Danach wählen wir die feste ganze Zahl $K$ hinreichend groß und verkleinern zuletzt die obere Schranke für $u$ weiter.

Bei $N<2K$ genügt direkt der homogene Vergleich von Popawala mit $d_N$ aus Leiter §1. Für feste $K$ sind alle in diesen Schritten nötigen Höhen und Argumente ab $|Z|\le 2\rho$ beschränkt, $c=O_K(u)$, Wahrscheinlichkeiten und Höheninkremente unterscheiden sich vom homogenen Vergleich mit Faktoren eins um höchstens $C_K u$. Mit der gleichmäßigen Lipschitzschranke von $d_h$ ergibt die Rekursion durch endlich viele Schritte $D=d_N(Z)+O_K(u)$. Wegen der unteren Steigungsschranke gilt somit (2) bei den beiden Gleichheiten für kleine feste obere Schranke von $u$. Dies schließt das Blatt ein.

Bei $N\ge2K$ benutze auf den Schichten $k=a+b<K$ den Testwert $A=A_0$ aus (22), ab Schicht $K$ den Wert $A=\bar A$. Am Start sei $Z=Z^{\rm loc}=2\rho$ oder $-2\rho$. Wie in Hilfssätze §2 verwende die Sekantensteigung von $v\mapsto[v]^+$ zwischen dem wahren und dem Testwert am Kind. Bei Gleichheit sei sie eins für strikt positive Werte und null sonst, einheitlich für beide eingehenden Wege und abhängig nur von den bis zum Kind gelesenen Präfixen. Die Induktionsannahme, $Z=r_A Z^{\rm loc}$ und die Vorzeichen der Testfunktionen ergeben (3) mit fester Konstante $C_3$. Die beim Neustart einer Induktionsstufe gewählte Normierung kann sich ändern, da hier allein die Vorzeichen der vorherigen Stufen benutzt werden.

Rolle die Differenz gemäß Hilfssätze §2 aus. Die mittlere Gesamtsumme der Gewichte pro Schicht ist nach (4) beschränkt. Der Blattfehler kostet daher nach (25), (12) höchstens $C(u+1/\sqrt{N+1})$. Die ersten $K$ Stufen kosten nach (26) höchstens $C(Ku+1/\sqrt K)$, da $N\ge2K$. Beim Wechsel von $A_0$ auf $\bar A$ in den Kindern der Schicht $K-1$ kommt nach (25) höchstens

$$
                   C\big(u+\log^2(K+2)/(K+1)^{1/4}\big)
$$

hinzu. Denn die Argumente der Kinder sind in beschränktem Abstand zu denen des Elternpunkts. Auf der Schicht $K-1$ liefert (4) für $1/\sqrt{1+|Z|}$ den Faktor $C/(K+1)^{1/4}$ durch Zerlegung bis zur Größe $\sqrt K$ und die triviale Abschätzung darüber. Der Logarithmus im Zähler kostet höchstens $C\log(K+2)$.

Die nichtvertauschten Vorzeichenteile des Mittelwerts weichen von den getrennten Mittelwerten gemäß (24) ab. Nach Aufsummation mit den Elterngewichten bleibt genau

$$
                \mathbb E\sum_{K+1\le a+b\le N}
                       (w_{a,b-1}-w_{a-1,b})J_{0,ab}.
$$

Dies folgt wie in Hilfssätze §2, weil auf beiden eingehenden Wegen am Kind derselbe Wert steht. Der Betrag ist nach (5) höchstens $C((K+1)^{-1/4}\log^2(K+2)+\sqrt u)$.

Für den verbleibenden Fehler aus der zweiten Zeile von (26) wenden wir (4), (12) an. Der Beitrag von $1/L$ und der von $|U|/L$ im festen Zentrum sind zusammen höchstens $Cu$. Für den letzteren ist wichtig, dass der Zusatzfaktor $|U|/\sqrt{k+1}$ bei der Intervallschranke in (4) bereits enthalten ist. Der übrige Zentrumsbeitrag kostet höchstens $Cu\sum_{k<N} ((k+1)(N-k+1))^{-1/2}\le Cu$. Schließlich gilt mit $H=N-k+1$

$$
  \sum_{k<N}\left(\frac uH+H^{-3/2}\right)
                \min\left(1,\frac{\sqrt H}{\sqrt{k+1}}\right)
        \le C\left(u+\frac{\log(N+2)}{\sqrt{N+1}}\right).
$$

Für $k\le N/2$ benutzt man den Faktor eins, danach die zweite Schranke im Minimum. Das ergibt insgesamt

$$
  |D_{\rm Start}-A_{\rm Start}|
      \le C\left(Ku+\sqrt u+
                       \frac{\log^2(K+2)}{(K+1)^{1/4}}\right).        \tag{28}
$$

Die Konstante ist unabhängig von $K$ und der späteren Verkleinerung der oberen Schranke für $u$. Wähle $K$ und dann diese obere Schranke so, dass (28) kleiner als $c_8\rho$ ist. Der Startwert $A_0$ hat Betrag mindestens $2c_8\rho$ und das richtige Vorzeichen. Mit $c_0$ genügend klein für diesen und den schon betrachteten endlichen Vergleich folgt (2) für alle Stufen.

## 8. Ableitung nach der Masse

### 8.1 Gleichmäßige Geschwisterschranke

Wir brauchen, dass die beiden positiven Teile der wahren Lücken nach den beiden Ergebnissen auf dem ersten Arm sich um höchstens $C/L$ unterscheiden. Wir arbeiten auf dem mit der Schicht wachsenden Bereich aus §2.

Wähle für diese Ableitung die festen Höheneinheiten $L/\sigma(p)$ am ursprünglichen Problem. Die beiden Höhen sind dann $L(p_A-p)/\sigma(p)$ und $L(p_B-p)/\sigma(p)$. Die Nachfolgerabbildung der Höhe bei festem Ergebnis hat Steigung $S/(S+1)$ bzw. $T/(T+1)$, die Änderung der Wahrscheinlichkeit hat Steigung $\sigma(p)/L$ und die beiden Geschwister sind in beschränktem Abstand. Bezeichne mit $\mathcal B$ die größte Lipschitzkonstante der skalierten Lücken in einer einzelnen Höhe über alle genannten Bereiche und Zustände. Für jedes feste Gitter ist sie endlich durch Induktion über die Rekursion. Die Werte sind stückweise polynomial in jeder einzelnen Höhe.

Auf einem offenen Intervall mit festen Entscheidungen rolle die Höhenableitung nach Beträgen aus. An jedem inneren Punkt kostet die Änderung der Erfolgswahrscheinlichkeit höchstens $C\mathcal B/L$, am Blatt beträgt der Ableitungsbetrag eins. Die fortgesetzten Beiträge tragen die Gewichte nach den Vorzeichen von $D$, weil die Nachfolgersteigungen höchstens eins sind. Bei einem identisch verschwindenden Kindwert sei $\pi=0$ für beide eingehenden Wege. Beginne zuerst bei $|Z^{\rm loc}|\le C_2$ an einem beliebigen Gitterpunkt. Für die Wahrscheinlichkeitsschätzung normiere die beiden Stapel wie in §2 ab diesem Punkt. Die Entscheidungen erfüllen (3), und (4) liefert somit eine beschränkte erwartete Gewichtssumme pro Schicht. Der Ableitungsbetrag ist höchstens $C+Cu\mathcal B$.

$Z^{\rm loc}$ hat in allen Zuständen beschränkte Schritte. Denn Änderungen der beiden Mittel kosten $O(1/L)$, und die Änderung von $1/\sigma(p_A)$ trifft höchstens einen Faktor $O(L)$ in der Definition von $Z^{\rm loc}$. Wähle $C_2$ größer als zwei plus diese Schrittgrenze. Außerhalb des genannten Bereichs wird daher bis zum ersten Eintritt oder zum Blatt nur der eine Arm gemittelt, dessen beide Nachfolger dasselbe strikte Vorzeichen haben. Der gesamte laufende Betrag bis dahin ist höchstens $Cu\mathcal B$. Somit gilt auf allen offenen Intervallen und durch Stetigkeit auch für die Lipschitzkonstante $\mathcal B\le C+Cu\mathcal B$. Für hinreichend kleines $u$ ist $\mathcal B$ also durch eine feste Konstante beschränkt. Dies beweist die Geschwisterschranke nach Rückskalierung.

### 8.2 Negative und positive Beiträge

Am Ursprung ist $Z^{\rm loc}=c(0,0)=\sqrt{n+1}\,(\tau/L)b(x,y,w)$ nichtnegativ und bei festem $L$ wachsend in $\tau$. Das folgt nach Konvergenz aus dem positiven Wert von $b$ am Entwicklungspunkt und den beschränkten Ableitungen, sofern $u$ klein genug ist. Ist $c(0,0)\ge2\rho$, genügt (2). Andernfalls bleibt die kleine Anfangskorrektur beim Erhöhen von $s$ bis $t$ erhalten.

Für die wirklichen Stapel ab dem Ursprung seien jetzt $X_a,Y_b$ die durch $\sigma(p)$ geteilten zentrierten Anzahlen der Erfolge. Auf jedem offenen Intervall mit festen Entscheidungen gilt wie in FesterHorizont (2), nach Umrechnung auf die aktuelle Skalierung,

$$
       -\frac{L^2}{\sigma(p)}\partial_s G_n
          =\mathbb E\sum_{a+b\le n} w_{ab}
                           \frac{L^2}{(s+a)^2}X_a c_{ab}.            \tag{29}
$$

Das Gewicht $w$ beruht auf den tatsächlichen Optimalentscheidungen. Bei identisch verschwindender Kindlücke auf einem offenen Intervall verwenden wir $\pi=0$ an diesem Kind, einheitlich für beide Eingänge und nur von den vorliegenden Präfixen abhängig. Die Größe $c_{ab}$ ist am Blatt eins und sonst die nichtnegative Differenz der positiven Teile der Geschwisterlücken nach dem ersten Arm. Sie ist im Innern nach §8.1 höchstens $C/L$. $c_{ab}$ in (29) bezeichnet keine Grenzverschiebung. Die Gewichte erfüllen (3) nach (2).

Bei einem negativen Summanden ist $X_a\le0$. Wir haben

$$
       \mathbb E[w_{ab}(-X_a)_+]\le
           C\,\frac{\log^2(a+2)+u^2a}{(a+1)\sqrt{b+1}}.              \tag{30}
$$

Tatsächlich ist das Vorwärtsereignis aus §3.1 auf beiden Stapeln nötig. Auf dem zweiten genügt dessen erstes Viertel mit Kosten $C/\sqrt{b+1}$. Auf dem ersten Stapel bei $R_a=r$ dürfen wir abgesehen von der Ausnahme mit Wahrscheinlichkeit $Ce^{-cr^2}(a+2)^{-10}$ in (11) höchstens $C_8\log(a+2)$ weitere kleine Abnahmen zulassen. Dann gilt nach (7)

$$
               X_a\ge-C(1+r)(\log(a+2)+u\sqrt a).
$$

Die Ausnahme kostet selbst mit $|X_a|\le C a$ höchstens den gewünschten Betrag, wegen Unabhängigkeit vom zweiten Stapel. Im übrigen Fall fordere das Vorwärtsüberleben im ersten Viertel und den Endwert zwischen der angegebenen Schranke und null. Das unveränderte mittlere Viertel liefert den Faktor $C(1+r)(\log(a+2)+u\sqrt a)/\sqrt{a+1}$, das Vorwärtsüberleben weitere $C(1+r)/\sqrt{a+1}$. Multipliziere mit der Betragsschranke für den Endwert und summiere über $r$ wie in §3.2. Das ergibt (30).

Auf einer Schicht $a+b=k$ summiert sich (30) zu höchstens $C(\log^3(k+2)/\sqrt{k+1}+u^2\sqrt{k+1})$ durch Aufteilung bei $k/2$. Für die letzte und die inneren Schichten zusammen ist der gesamte negative Betrag in (29) folglich höchstens

$$
       C\left(
          \frac{\log^3(n+2)}{\sqrt n}+u^2\sqrt n+
            \frac{\sqrt n\log^3(n+2)+u^2 n^{3/2}}L
         \right).                                                    \tag{31}
$$

Der positive Beitrag ist mindestens $c_9\sqrt n$ mit $c_9>0$ unabhängig von weiterer Verkleinerung der oberen Schranke für $u$. Zur Kontrolle der Konstanten gebe ich den nötigen Vergleich an.

Für jedes Blatt $a+b=n$ mit $a,b\in[n/3,2n/3]$ fordere auf beiden unabhängigen Stapeln bis zur jeweiligen Länge $m$ die Bedingung

$$
           W_l\ge c_{10}+C_{10}l\sqrt n/L
                    \quad(1\le l\le m),\qquad W_m\ge c_{10}\sqrt m ,
$$

wobei $W=X$ oder $Y$. Nach Hilfssätze §4 hat dies für einen einzelnen Stapel Wahrscheinlichkeit mindestens $c_{11}/\sqrt m$. Die gemeinsamen Kosten sind in Wahrscheinlichkeit mindestens $c_{12}/n$.

Auf dem ersten Rand ist nach Konvergenz und der Darstellung von $B$

$$
        Z^{\rm loc}\ge c_{13} X_i-C i\sqrt n/L \qquad(i\ge1)
$$

auf diesen Ereignissen, denn $X_i>0$ und $\sigma(p)/\sigma(p_A)$ ist gleichmäßig von null getrennt. Auf dem zweiten Rand gilt entsprechend

$$
        Z^{\rm loc}\le -c_{13} Y_j+2\rho+C j\sqrt n/L \qquad(j\ge1).
$$

Für die letzte Abschätzung benutzt man, dass $\sqrt H\,b(x,y,w)$ bei einem Schritt nicht wächst, da $H/L\le2u$ und $b$ positiv mit beschränkten Ableitungen ist. Wähle $C_{10}$ hinreichend groß und $\rho$ vorab klein gegenüber $c_{13}c_{10}$. Dann erzwingt (2) die jeweiligen strikten Vorzeichen an beiden Rändern. Beide Ränder haben also Gewicht eins, damit auch das gesamte Rechteck bis zum betreffenden Blatt. Dessen positiver Endwert beträgt mindestens $c_{14}\sqrt n$. Über mindestens $c_{15}n$ solche Blätter ergibt sich die behauptete untere Schranke.

Wähle die obere Schranke für $u$ schließlich so klein und dann $n$ so groß, dass (31) kleiner als $c_9\sqrt n$ ist. Damit ist $-\partial_s G_n>0$ auf allen offenen Intervallen mit festen Entscheidungen im betrachteten Bereich. Die Lücke ist bei festem $n$ stetig und stückweise rational mit endlich vielen Teilen. Integration bis $s=t$, wo sie nach Symmetrie verschwindet, beweist die strikte Aussage bei kleiner Anfangskorrektur. Zusammen mit den bereits behandelten Fällen folgt (1). $\square$

## 9. Lokale Kontrollen

[linear.py](linear.py) prüft 486 stationäre Gleichungen und 108 konstante Abschnitte nach der vierfachen Mittelung (20) mit exakter Bruchrechnung. Die Schritte vor Normierung sind $(m,-1)$ und $(1,-m)$ für $m=1,2,3$, die Leiterhöhen werden mit der Faktorisierung aus Leiter §2 überprüft. Hinzu kommen 39 exakte Koeffizientengleichungen der Beta-Identität aus §3.2. Die Tests sind auf diese Einzelrechnungen beschränkt.
